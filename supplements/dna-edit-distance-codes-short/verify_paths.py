"""Exhaust all paths from the displayed codes staying at size 375 or above."""
from collections import Counter, defaultdict, deque
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify import image, require, GROUP
from verify_families import OPS
from verify_swaps import mask, closed, bits, as_words, word
from verify376 import read


def part(parents):
    codes = {mask(image(x,g) for x in c) for c in parents for g in OPS}
    start = mask(parents[0])
    require(len(codes)==384 and start in codes,"all parents")
    reached = {start}
    stack = [start]
    while stack:
        c = stack.pop()
        for d in codes-reached:
            if (c & ~d).bit_count()==1:
                reached.add(d)
                stack.append(d)
    require(len(reached)==8, "eight connected parents")
    images = [{mask(image(x,g) for x in as_words(c)) for c in reached} for g in OPS]
    require(len(images)==48 and set.union(*images)==codes and
            sum(map(len,images))==len(codes), "disjoint images")
    core = frozenset.intersection(*(frozenset(image(v,g) for v in parents[0]) for g in GROUP))
    core -= {image("0110110",g) for g in GROUP}
    keys = {g:mask(image(x,g) for x in core) for g in OPS}
    k = mask(core)
    require(k.bit_count()==354 and len(set(keys.values()))==8, "core orbit")
    require(min((k&~a).bit_count() for a in keys.values() if k!=a)>=330, "different cores")
    actions = [g for g,v in keys.items() if v==k and g!=("0123",False)]
    require(len(actions)==5, "stabilizer")
    target = {c for c in codes if k&~c==0}
    require(len(target)==48, "orientation size")
    print("connected by one replacement",len(reached),"same core",len(target),flush=True)
    return target, k, actions


class Components:
    def __init__(self):
        self.parent = {}

    def root(self,c):
        if c not in self.parent:
            self.parent[c] = c
        a = c
        while self.parent[a]!=a:
            a = self.parent[a]
        while self.parent[c]!=c:
            self.parent[c], c = a, self.parent[c]
        return a

    def join(self,a,b):
        x,y = self.root(a),self.root(b)
        if x!=y:self.parent[y] = x



def neighborhood(c):
    once = twice = 0
    for i in bits(c):
        row = closed(i)
        twice |= once & row
        once |= row
    require(not twice & c, "conflict within code")
    return ((1<<16384)-1)^once, once & ~twice & ~c


def explore(parents, alternate):
    top, core, actions = part(parents)
    components = Components()
    direct = Counter()
    for c in top:
        eligible, _ = neighborhood(c)
        require(not eligible and c.bit_count()==376, "parent accepts an addition")
        for i in bits(c):
            direct[c^(1<<i)] += 1
            components.join(c,c^(1<<i))
    require(Counter(direct.values())=={1:17904, 2:72}, "direct deletions")
    print("direct subsets",len(direct), sorted(Counter(direct.values()).items()),flush=True)
    queue = deque(sorted(direct))
    depth = dict.fromkeys(direct, 0)
    # Records for each possible deletion. Free additions at C lead only
    # to extendible neighbors and need not be materialized one by one.
    rows = []
    steps = Counter()
    sizes = Counter()
    max_removed = 0
    near = Counter()
    transformations = [[int(image(word(i),g),4) for i in range(1<<14)] for g in actions]
    while queue:
        c = queue.popleft()
        require(c.bit_count()==375,"replacement size")
        layer = depth[c]
        max_removed = max(max_removed,(core&~c).bit_count())
        # Any symmetry fixing a 374-subset of c moves at most one element.
        for g in transformations:
            outside=0
            for i in bits(c):
                if not ((c >> g[i]) & 1):
                    outside+=1
                    if outside>=2:break
            if outside<2: near[outside]+=1
        sizes[layer] += 1
        free, single = neighborhood(c)
        for q in bits(free):
            require((c | (1 << q)) in top, "unknown extension")
        require(free.bit_count()==direct[c], "parent counts")
        moves = defaultdict(list)
        for q in bits(single):
            lost = c & closed(q)
            require(lost.bit_count()==1,"unique neighbor")
            d = c ^ lost ^ (1<<q)
            moves[lost.bit_length()-1].append(d)
            components.join(c,d)
            if d not in depth:
                depth[d]=layer+1
                queue.append(d)
            steps[layer] += 1
        rows.append((c,free.bit_count(),moves))
        if len(rows)%3000==0:
            print("done",len(rows),"remaining",len(queue),flush=True)
        require(len(depth)<100000,"unexpected component size")
    print("layers",sorted(sizes.items()),"unique-blocker moves",sorted(steps.items()),flush=True)
    require(depth.get(mask(alternate))==1, "alternative witness")
    roots = {components.root(c) for c in top | set(depth)}
    require(len(roots)==1, "one component per core")
    require(not near and max_removed==4, "separation and stabilizers")
    require(sizes=={0:17976, 1:2496, 2:1332, 3:828, 4:288, 5:72}, "distance layers")
    require(steps=={0:58848, 1:14904, 2:8484, 3:5076, 4:1704, 5:384}, "moves")
    print("components",len(roots),"symmetries",near,"most removed",max_removed,flush=True)
    # For B=C-{x}, the possible additions are x, each word already free
    # at C, and every new word whose unique blocker in C is x.
    tally = Counter()
    for c,n,moves in rows:
        basic = (n+int(c in direct),int(c not in direct))
        tally[basic] += 375-len(moves)
        for v in moves.values():
            extendible = sum(d in direct for d in v)
            tally[basic[0]+extendible,basic[1]+len(v)-extendible] += 1
    counts = {}
    for pair,n in sorted(tally.items()):
        k=sum(pair)
        require(k>0 and n%k==0,"incidence division")
        counts[pair] = n//k
    require(sum(sum(pair)*k for pair,k in counts.items())==375*len(depth),"incidences")
    require(counts=={
        (0,1):1854072, (0,2):11748, (0,3):312, (2,0):3327744,
        (2,1):2304, (2,2):96, (3,0):26856, (4,0):36,
    }, "374-word subsets by possible additions")
    require(all(n%6==0 for n in counts.values()), "374-word orbits")
    require(sum(n for (a,b),n in counts.items() if a)*8==26856288,
            "overlap with the two-deletion calculation")
    print("one orientation",len(top),len(depth),sum(counts.values()),"types",counts,flush=True)
    print("labeled",8*len(top),8*len(depth),8*sum(counts.values()),flush=True)
    print("with direct parent",sum(n for (a,b),n in counts.items() if a),flush=True)
    print("classes",len(top)//6,len(depth)//6,sum(counts.values())//6,flush=True)
    return sizes, counts


def main():
    reps = [read(376,suffix=s) for s in ("", *"bcdefgh")]
    example = read(375, (7894,18734,25919,15073,2505), suffix="b")
    require(example == (reps[0]-{"0000130","0030021"})|{"0030131"}, "witness change")
    abc = str.maketrans("0123","ACGT")
    require((HERE/"words375b.txt").read_text(encoding="ascii").split()
            == [x.translate(abc) for x in sorted(example)], "word list")
    explore(reps,example)


if __name__=="__main__":
    main()
