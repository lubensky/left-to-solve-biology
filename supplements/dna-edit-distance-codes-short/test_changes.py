"""Cross-check on small random graphs without using the search recurrence."""
from itertools import combinations
from random import Random
from collections import Counter
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_changes as verifier
from verify_changes import bits, circuits, require, support_table

def exhaustive(by, conflict, limit):
    edges={(word,row) for row,words in by.items() for word in words}
    before=sorted({v for row in by for v in row})
    after=sorted({w for w,_ in edges})
    result=set()
    for r in range(2,limit+1):
        for added in combinations(after,r):
            if any(j in conflict[i] for i,j in combinations(added,2)):
                continue
            for lost in combinations(before,r):
                if not set(added).isdisjoint(lost):
                    continue
                actual={q:tuple(v for v in lost if v in conflict[q]) for q in added}
                if any((q,row) not in edges for q,row in actual.items()):
                    continue
                if any(len({v for q in subset for v in actual[q]})<=s
                       for s in range(1,r) for subset in combinations(added,s)):
                    continue
                result.add((lost,added))
    return result

def test_trials(rng,t):
    counts=Counter()
    for test in range(t):
        m=rng.randint(4,8)
        limit=rng.randint(2,min(m,7))
        shared=rng.randint(0,3)
        new=list(range(m-shared,m-shared+rng.randint(4,8)))
        all_ids=sorted(set(range(m)).union(new))
        conflict={q:{q} for q in all_ids}
        for a,b in combinations(all_ids,2):
            rate=(0.12 if a in new and b in new else (0.25,0.5,0.75)[test%3])
            if rng.random()<rate:
                conflict[a].add(b)
                conflict[b].add(a)
        by={}
        for q in new:
            actual=[v for v in range(m) if v in conflict[q] and v!=q]
            for k in range(2,limit+1):
                for key in combinations(actual,k):
                    if rng.random()<(0.43 if test%2 else 1):
                        by.setdefault(key,[]).append(q)
        truth=exhaustive(by,conflict,limit)
        observed=[]
        circuits(by,lambda q:conflict[q],lambda q:sum(1<<j for j in conflict[q]),
                 limit,lambda old,add:observed.append((old,tuple(sorted(add)))))
        require(set(observed)==truth and len(observed)==len(truth),f"enumeration {test}")
        counts.update(len(old) for old,_ in observed)
    print("graphs",t,"exact circuits",sorted(counts.items()),flush=True)
    require(min(counts.get(k,0) for k in range(2,6))>0,"test coverage")

def test_columns(rng,t):
    original=verifier.PARTITION
    trials=solutions=0
    try:
        for i in range(t):
            m=rng.randint(5,14)
            groups=[[] for _ in range(rng.randint(2,m))]
            for v in range(m):
                rng.choice(groups).append(v)
            verifier.PARTITION=[",".join(map(str,g)) for g in groups if g]
            graph=[0]*m
            for a,b in combinations(range(m),2):
                if any(a in g and b in g for g in groups) or rng.random()<0.17:
                    graph[a]|=1<<b
                    graph[b]|=1<<a
            live=rng.getrandbits(m) or 1
            for k in range(1,m+1):
                expected={tuple(tup) for tup in combinations(bits(live),k)
                          if all(not graph[a]>>b&1 for a,b in combinations(tup,2))}
                if not expected:
                    break
                n,cols=support_table(graph,live,k)
                actual={tuple(j for j,c in enumerate(cols) if c>>i&1) for i in range(n)}
                require(len(actual)==n and actual==expected,f"incidence {i}")
                trials+=1
                solutions+=n
    finally:
        verifier.PARTITION=original
    print("columns",trials,"distinct solutions",solutions,flush=True)

if __name__=="__main__":
    rng=Random(23513873)
    test_columns(rng,150)
    test_trials(rng,180)
