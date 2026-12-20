"""Count a family of 374-word quaternary edit codes closed under single exchanges.

This check uses the Python standard library. The old deletion list selects
an initial subgraph only. No maximality of that subgraph is assumed.
"""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, image, bits, require
from verify374 import witness, transformed
from verify_extension import EXCLUDE, PARTITION, candidates
from verify_families import OPS, check_family, reversal_possible

UNIVERSE = (1 << 16384) - 1
EMPTY = (0, 0, 0)
UNIT = (1, UNIVERSE, UNIVERSE)


def word(i):
    return "".join(str(i >> p & 3) for p in range(12, -1, -2))


def mask(words):
    return sum(1 << int(x,4) for x in set(words))


def as_words(m):
    return frozenset(word(i) for i in bits(m))


@lru_cache(maxsize=None)
def closed(i):
    # All words within two edits, including the center. For length seven,
    # use up to two substitutions, or delete once and insert once.
    x = word(i)
    neighbors = set()
    for a,b in combinations(range(7),2):
        for u,v in product("0123", repeat=2):
            neighbors.add(x[:a]+u+x[a+1:b]+v+x[b+1:])
    for a in range(7):
        y = x[:a]+x[a+1:]
        for b in range(7):
            for u in "0123":
                neighbors.add(y[:b]+u+y[b:])
    return mask(neighbors)


def plus(a,b):
    # Union of disjoint sets of solutions. A bit is an existential claim.
    return a[0]+b[0], a[1] | b[1], a[2] | b[2]


def times(a,b):
    # Cartesian product of independent choices on disjoint vertex sets.
    # A probe conflicts with at most one element of a combined solution
    # precisely if it is clear on one side and hits at most one on the other.
    return a[0]*b[0], a[1] & b[1], (a[1] & b[2]) | (a[2] & b[1])


def counter(words, graph):
    # For each subproblem return the number of independent sets of exactly
    # the requested size, and two masks over *all* 4^7 probe words.
    # A bit in the first (second) mask means there exists such a set with
    # zero (at most one) selected words in the closed ball of that probe.
    blocks = [tuple(map(int, row.split(","))) for row in PARTITION]
    require(sorted(v for row in blocks for v in row)==list(range(len(words))), "partition")
    require(all(graph[i]>>j & 1 for row in blocks for i,j in combinations(row,2)), "cliques")
    cliques = [sum(1<<i for i in row) for row in blocks]
    owner = {i:c for c in cliques for i in bits(c)}
    out = [g & ~owner[i] for i,g in enumerate(graph)]
    singles = [(1, UNIVERSE ^ closed(int(w,4)), UNIVERSE) for w in words]

    @lru_cache(maxsize=90000)
    def solve(live,k):
        if k==0:
            return UNIT
        if live.bit_count() < k:
            return EMPTY
        groups = [c & live for c in cliques if c & live]
        if len(groups) < k:
            return EMPTY
        if len(groups)==k:
            fixed = sum(c for c in groups if c.bit_count()==1)
            if fixed:
                ban = 0
                for i in bits(fixed):
                    ban |= out[i]
                if ban & fixed:
                    return EMPTY
                value = solve(live & ~(ban | fixed), k-fixed.bit_count())
                if value[0]:
                    for i in bits(fixed):
                        value = times(value,singles[i])
                return value
        choices = []
        for c in groups:
            n = sum((out[i]&live).bit_count() for i in bits(c))
            if n:
                choices.append((-c.bit_count(),n,c))
        if not choices:
            # Mutually isolated cliques. Use the coefficient of degree k
            # in their independent-set polynomial with the same two masks.
            co = [UNIT]+[EMPTY]*k
            for c in groups:
                choose = EMPTY
                for i in bits(c):
                    choose = plus(choose,singles[i])
                for j in range(k,0,-1):
                    co[j] = plus(co[j],times(co[j-1],choose))
            return co[k]
        c = max(choices)[2]
        rest = live ^ c
        total = solve(rest,k) if len(groups)>k else EMPTY
        for i in bits(c):
            sub = solve(rest & ~out[i],k-1)
            if sub[0]:
                total = plus(total,times(singles[i],sub))
        return total
    return solve


def start(e):
    common = frozenset.intersection(*transformed(e, GROUP))
    early = ("1201021", "0100033", "0103130", "0111203", "1022331", "1100213",
             "1212023", "0012033", "0111331", "1010333", "1022113", "1033023")
    old = common - {image(w, h) for w in early for h in GROUP}
    extra = ("1121013", "0001302", "1020212", "1101133", "0123113", "0132101")
    core = old - {image(w, h) for w in extra for h in GROUP}
    require((len(common), len(old), len(core)) == (345, 276, 240), "third core")
    return core


def select(core):
    words, full_graph = candidates(core)
    drop = {image(w,h) for w in EXCLUDE for h in GROUP}
    require(drop<=set(words), "selected orbits")
    w = [s for s in words if s not in drop]
    require(len(w)==291 and transformed(frozenset(w),GROUP)=={frozenset(w)}, "pool")
    graph = []
    for i,x in enumerate(w):
        near = closed(int(x,4))
        graph.append(sum(1<<j for j,y in enumerate(w) if i!=j and near>>int(y,4)&1))
    ids = {x:i for i,x in enumerate(w)}
    inv = {i:ids[x] for i,x in enumerate(words) if x in ids}
    require(graph==[sum(1<<inv[j] for j in bits(full_graph[i]) if j in inv)
                    for i in inv], "independent edges")
    return w, graph


def reach(core):
    words, graph = select(core)
    solve = counter(words,graph)
    base, pool = mask(core), mask(words)
    require(not (base & pool), "disjoint")
    # For each family, a code is the disjoint union of z and a subset
    # of 'pool'. Its non-pool part z therefore identifies the family.
    queue, seen = [], set()
    def schedule(z):
        require(not (z & pool), "outside the pool")
        if z in seen:
            return
        orbit = {mask(v) for v in transformed(as_words(z),GROUP)}
        require(z in orbit and not (seen & orbit), "orbit")
        seen.update(orbit)
        queue.append((z,len(orbit)))

    schedule(base)
    labeled = 0
    for z, size in queue:
        used = twice = 0
        for i in bits(z):
            b = closed(i)
            require(b & z == 1<<i, "fixed part")
            twice |= used & b
            used |= b
        allowed = UNIVERSE ^ used
        live = sum(1<<j for j,x in enumerate(words) if allowed>>int(x,4)&1)
        k = 374-z.bit_count()
        require(0<k<=len(words), "residual size")
        count, clear, at_most_one = solve(live,k)
        require(count>0 and not (clear & ~at_most_one), "reachable state")
        require(not (allowed & clear), "a 375-word completion exists")
        if z == base:
            require(count==919218 and not reversal_possible(words,graph,k), "initial count")
        lost = sorted(as_words(base & ~z))
        extra = sorted(as_words(z & ~base))
        print("lost",lost,"added",extra,"copies",size,"ways",count,flush=True)
        labeled += size*count

        # A new word with one conflict in z must cause no further
        # conflicts in the pool. Its unique fixed neighbor leaves z.
        for i in bits((used & ~(twice|z)) & clear):
            old = closed(i) & z
            require(old.bit_count()==1,"unique incompatible fixed word")
            schedule((z ^ old) | ((1<<i) & ~pool))

        # With zero conflicts in z, a non-pool addition replaces one
        # selected pool word. Two pool words exchanging leave z unchanged.
        for i in bits((allowed & ~pool) & at_most_one):
            schedule(z | (1<<i))
    print("different parts",len(seen),"representatives",len(queue),"codes",labeled,solve.cache_info())
    solve.cache_clear()
    return seen, labeled, pool


def other(examples, size, details, fixed, release=()):
    images, number, classes = check_family(examples,size,details,fixed,release)
    core = frozenset.intersection(*(v for ex in examples for v in transformed(ex,GROUP)))
    core -= {image(w,h) for w in release for h in GROUP}
    require(len(core)==size and core in images,"core")
    words, graph = candidates(core)
    # The core is retained in every code of this family. To remove an
    # element of the core, a new word must have exactly one core neighbor.
    # Otherwise it either conflicts twice, or could have been added to the
    # old code outright, contradicting the maximum with this fixed core.
    used = twice = 0
    z = mask(core)
    for i in bits(z):
        b = closed(i)
        twice |= used & b
        used |= b
    require(mask(words)==UNIVERSE ^ used,"free words")
    nbr = [closed(int(w,4)) for w in words]

    @lru_cache(maxsize=60000)
    def optimum(live):
        # Maximum cardinality and all probes avoided by some maximum set.
        if not live:
            return 0,UNIVERSE
        component = todo = live & -live
        while todo:
            b = todo & -todo
            new = graph[b.bit_length()-1] & live & ~component
            todo = (todo ^ b) | new
            component |= new
        if component!=live:
            a,x = optimum(component)
            b,y = optimum(live ^ component)
            return a+b, x & y
        v = max(bits(live), key=lambda i:(graph[i]&live).bit_count())
        rest = live ^ (1<<v)
        a,x = optimum(rest)
        b,y = optimum(rest & ~graph[v])
        b += 1
        y &= ~nbr[v]
        return max(a,b), (x if a>=b else 0) | (y if b>=a else 0)

    best, avoidable = optimum((1<<len(graph))-1)
    optimum.cache_clear()
    require(size+best==374 and not (avoidable & used & ~(twice|z)), "external exchange")
    return images, number, classes


def verify():
    a,b,c,d,e,f,g,h = [witness("Code374"+suffix+".lean") for suffix in ("","b","c","d","e","f","g","h")]
    witnesses = [transformed(t,OPS) for t in (a,b,c,d,e,f,g,h)]
    require([len(t) for t in witnesses]==[24,24,48,48,48,24,48,48], "witness orbits")
    require(all(i.isdisjoint(j) for i,j in combinations(witnesses,2)), "distinct witnesses")
    d = frozenset(image(v,("0321",False)) for v in d)
    p,x,r = other((a,b),363,[(25,42,11,6)],[6,6,0,0,0,0])
    q,y,s = other((c,d),324,[(31,66,14,129),(75,126,36,22016)],
                  [2840064,0,0,0,0,0],("0011310","1130113","0101201"))
    fourth,z,t = other((f,),370,[(9,12,4,3)],[3,3,0,0,0,0])

    core = start(e)
    third = transformed(core,OPS)
    require(len(third)==8 and transformed(core,GROUP)=={core},"stabilizer")
    copies = p | q | third | fourth
    require(len(copies)==32 and min(len(i|j) for i,j in combinations(copies,2))==465, "separation")
    seen, ways, pool = reach(core)
    require(len(seen)==49 and ways==1037118,"expanded third family")
    for example in (e,g,h):
        require((mask(example) & ~pool) in seen,"member")
    require(len(core-h)==3,"eighth example")
    # At most three omissions identify the underlying core uniquely,
    # even across all eight images of each of the four families.
    require(max((mask(core)&~v).bit_count() for v in seen)==3, "omission budget")
    require(465-2*3>374,"unique core")
    for v in seen:
        if v!=mask(core):
            require(len(transformed(as_words(v),GROUP))==6,"free noninitial orbit")
    # For the initial part reach() excludes reversal. The pure 3-cycle
    # fixes just 0000000, so a size congruent to 2 mod 3 is impossible.
    # Every nontrivial subgroup of GROUP contains reversal or the 3-cycle.
    require(374%3==2 and ways%6==0,"initial stabilizers")
    labeled, classes = x+y+z+8*ways, r+s+t+ways//6
    require((labeled,classes)==(31017528,646200),"totals")
    print(labeled,"labeled codes of size 374 in",classes,"classes")
    print("No word can be added. Every valid single exchange stays in the family.")
    return labeled, classes


if __name__=="__main__":
    verify()
