"""Classify two-word deletions from the eight 376-word witnesses."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import distance, image, require, signatures
from verify374 import transformed
from verify_families import OPS
from verify376 import read, deletions


def bit(x):
    return 1 << int(x, 4)


@lru_cache(maxsize=60000)
def compatible(x, y):
    return distance(x, y) >= 3


def hamming_ball(w):
    return {w[:i]+a+w[i+1:j]+b+w[j+1:]
            for i,j in combinations(range(7),2)
            for a,b in product("0123",repeat=2)}


def analyze(reps, witness):
    family = set().union(*(transformed(c, OPS) for c in reps))
    require(len(family)==384 and len(reps)==8, "eight free orbits")
    results = Counter()
    leaves = {}
    occurrences = Counter()
    sample = None
    hole_count = Counter()
    for m, c in enumerate(reps):
        require(len(c)==376, "parent size")
        owner = {}
        for w in c:
            for sig in set(signatures(w)):
                require(sig not in owner, "within parent")
                owner[sig] = w
        one = defaultdict(list)
        two = defaultdict(list)
        for word in map("".join, product("0123", repeat=7)):
            if word in c:
                continue
            hits = {owner[s] for s in signatures(word) if s in owner}
            require(hits, "parent accepts another word")
            if len(hits)==1:
                one[next(iter(hits))].append(word)
            if len(hits)==2:
                two[tuple(sorted(hits))].append(word)

        balls = {x:hamming_ball(x) for x in c}
        coverage = Counter(y for h in balls.values() for y in h)
        require(len(coverage)==4**7, "parent Hamming covering radius")
        maps = []
        close = []
        for g in OPS:
            translate = {v:image(v, g) for v in c}
            other = frozenset(translate.values())
            maps.append((g, sum(bit(v) for v in other), translate))
            diff = c ^ other
            if len(diff)<=4:
                close.append((diff, translate))
        require(len(maps)==48, "group size")
        total = 0
        for a,b in combinations(sorted(c), 2):
            total += 1
            rest = one.get(a, []) + one.get(b, []) + two.get((a,b), [])
            if not rest:
                # The only parent is c itself. A symmetry fixing this
                # deletion pair as a subcode would also have to fix c.
                results[1,2,0,1] += 1
                continue
            s = c - {a,b}
            add = [a,b]+rest
            paired = set()
            count = 0
            for u,v in combinations(add, 2):
                if compatible(u,v):
                    require(s | {u,v} in family, "new parent")
                    paired.update((u,v))
                    count += 1
            require(count and a in paired and b in paired, "restoring lost words")
            single = set(add) - paired
            # A symmetry stabilizes S iff C xor g(C) equals D xor g(D)
            # for D={a,b}. Only images with difference at most four matter.
            stab = sum(diff == ({a,b} ^ {tr[a],tr[b]}) for diff,tr in close)
            require(stab >= 1 and count % stab == 0 and 48 % stab == 0, "stabilizer")
            results[count, len(add), len(single), stab] += 1
            for x in single:
                orbit = {mask ^ bit(tr[a]) ^ bit(tr[b]) ^ bit(image(x, g))
                         for g, mask, tr in maps}
                key = min(orbit)
                require(leaves.setdefault(key,len(orbit))==len(orbit), "orbit")
                occurrences[key] += 1
                require(x in two[(a,b)], "isolated word has two blockers")
                uncovered = {w for w in balls[a] | balls[b]
                             if coverage[w] == int(w in balls[a])+int(w in balls[b])}
                holes = uncovered - hamming_ball(x)
                hole_count[len(holes)] += 1
                if s | {x} == witness:
                    require(not holes and sample is None, "second witness")
                    sample = m, a, b, x
        require(total==70500, "pairs")
        print("parent",m+1,"distinct singleton blockers",len(one),"double blockers",len(two),
              "near symmetries",len(close),"maximal classes so far",len(leaves),flush=True)

    labeled = classes = 0
    detailed = []
    for (count, degree, isolated, stab), hits in sorted(results.items()):
        require(hits*stab % count == 0, "orbit quotient")
        q = hits*stab//count
        n = q*(48//stab)
        detailed.append((count,degree,isolated,stab,n,q))
        labeled += n
        classes += q
    require(sum(k*n for k,d,j,s,n,q in detailed)==384*70500, "parent sum")
    require(sum(j*n for k,d,j,s,n,q in detailed)==sum(48*h for h in occurrences.values()),
            "maximal incidence")
    require(all(48*occurrences[k] % size == 0 for k,size in leaves.items()), "boundary quotient")
    print("deletions",labeled,classes,"table",detailed,flush=True)
    print("maximal",sum(leaves.values()),len(leaves),"sample",sample,flush=True)
    print("multiplicity",sorted(Counter((s,48*occurrences[k]//s) for k,s in leaves.items()).items()),flush=True)
    require(set(leaves.values())=={48} and set(occurrences.values())=={1}, "unique origins")
    require(hole_count == {0:308, 1:94, 2:14}, "Hamming coverage")
    print("Maximal classes by number of words outside Hamming radius two", sorted(hole_count.items()))
    return detailed, sum(leaves.values()), len(leaves), sample


def main():
    reps=[read(376, suffix=s) for s in ("", *"bcdefgh")]
    family = set().union(*(transformed(c, OPS) for c in reps))
    before = deletions(reps, family)
    require(before == (143808, 2996, {1:143232, 2:576}), "extendible subcodes")
    second = read(375, suffix="b")
    rows, maximal, classes, sample = analyze(reps, second)
    require(rows == [
        (1, 2, 0, 1, 26621952, 554624),
        (1, 3, 1, 1, 18432, 384),
        (1, 4, 2, 1, 768, 16),
        (2, 3, 0, 1, 214848, 4476),
        (4, 4, 0, 1, 288, 6),
    ], "two-word deletions")
    require((maximal, classes, sample)==(19968,416,(0,"0000130","0030021","0030131")),
            "maximal size-375 codes")
    print("Size 375, labeled and classes", before[0]+maximal, before[1]+classes)
    print("Size 374, labeled and classes", sum(r[4] for r in rows), sum(r[5] for r in rows))


if __name__=="__main__":
    main()
