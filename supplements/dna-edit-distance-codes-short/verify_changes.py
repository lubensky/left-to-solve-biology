"""Exact tests for simultaneous changes in a family of 374-word codes."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from time import perf_counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_swaps import (PARTITION, GROUP, bits, closed, require, mask, as_words,
                          transformed, select, start, reach, witness)


def support_table(graph, allowed, target):
    """Bit i of column v specifies membership of v in completion i."""
    cliques=[sum(1<<int(i) for i in row.split(',')) for row in PARTITION]
    owner={i:c for c in cliques for i in bits(c)}
    out=[m&~owner[i] for i,m in enumerate(graph)]
    require(set(owner)==set(range(len(graph))) and sum(c.bit_count() for c in cliques)==len(graph),"partition")
    require(all((graph[i]|(1<<i))&c==c
            for c in cliques for i in bits(c)),"cliques")

    @lru_cache(maxsize=80000)
    def visit(live,k):
        if not k:
            return 1,{}
        if live.bit_count()<k:
            return 0,{}
        parts=[c&live for c in cliques if c&live]
        if len(parts)<k:
            return 0,{}
        if len(parts)==k:
            force=sum(c for c in parts if not c&(c-1))
            if force:
                ban=0
                for i in bits(force):
                    ban|=out[i]
                if ban&force:
                    return 0,{}
                n,y=visit(live&~(force|ban),k-force.bit_count())
                if not n:
                    return 0,{}
                ones=(1<<n)-1
                return n,{**y,**dict.fromkeys(bits(force),ones)}
        # Concatenate disjoint blocks of columns. Every solution either
        # skips this clique entirely or contains exactly one of its members.
        c=max(parts,key=lambda b:(-b.bit_count(),sum((out[i]&live).bit_count() for i in bits(b))))
        rest=live^c
        total,row=visit(rest,k) if len(parts)>k else (0,{})
        row=row.copy()
        for i in bits(c):
            n,other=visit(rest&~out[i],k-1)
            if n:
                for j,q in other.items():
                    row[j]=row.get(j,0)|(q<<total)
                row[i]=((1<<n)-1)<<total
                total+=n
        return total,row

    n,row=visit(allowed,target)
    visit.cache_clear()
    require(n>0 and sum(x.bit_count() for x in row.values())==n*target,"incidence")
    support=[row.get(i,0) for i in range(len(graph))]
    for i,c in enumerate(support):
        if c:
            require(allowed>>i&1 and c.bit_length()<=n,"column")
            require(all(not (c&support[j]) for j in bits(graph[i])),"independence")
    return n,support


def circuits(by, possible, neighborhood, limit, examine, verbose=False):
    """Enumerate strict balanced exchanges up to the specified size."""
    from bisect import bisect_left

    old=sorted({v for e in by for v in e})
    rank={v:i for i,v in enumerate(old)}
    root_order=sorted(by,key=lambda e:(len(e),e))
    probes=[(q,e) for e in root_order for q in by[e]]
    incident=[[] for v in old]
    bad={}
    required=[]
    impossible=[]
    for i,(q,e) in enumerate(probes):
        if q not in bad:
            bad[q]=sum(1<<rank[v] for v in possible(q) if v in rank)
        b=sum(1<<rank[v] for v in e)
        require(not b&~bad[q],"inconsistent blocker set")
        required.append(b)
        impossible.append(bad[q]^b)
        for v in e:
            incident[rank[v]].append(i)

    # In a row for vertex j, each five-bit slot counts the remaining
    # allowance plus 16 minus the number of unselected blockers. Start
    # by discounting j and add one for each other already selected blocker.
    # A slot fits exactly when its high bit is set.
    rows=[]
    for j,row in enumerate(incident):
        init=ones=0
        shared=[0]*len(old)
        for pos,i in enumerate(row):
            slot=1<<(5*pos)
            init|=(17-len(probes[i][1]))*slot
            ones|=slot
            for v in bits(required[i]^(1<<j)):
                shared[v]|=slot
        rows.append(([init+ones*t for t in range(limit+1)],ones<<4,shared,row))

    stack=[]
    removed=bytearray(len(probes))
    nodes=0
    strict=Counter()

    def visit(used, once, avoid, denied):
        nonlocal nodes
        nodes+=1
        b=used.bit_count()
        require(b<=limit,"exchange size")
        if len(stack)==b:
            if once:
                return
            # Every proper nonempty subset of the new words must have
            # more neighbors than its cardinality. Singletons have at
            # least two neighbors by construction.
            for s in range(2,b):
                for sub in combinations(stack,s):
                    hits=0
                    for i in sub:
                        hits|=required[i]
                    if hits.bit_count()<=s:
                        return
            strict[b]+=1
            examine(tuple(old[v] for v in bits(used)),tuple(probes[i][0] for i in stack))
            return

        # A singly covered vertex must acquire a second neighbor.
        # Otherwise a connected exchange can continue via any used vertex.
        take=once&-once if once else used
        undo=[]
        while take:
            bit=take&-take
            take^=bit
            base,top,shared,row=rows[bit.bit_length()-1]
            score=base[limit-b]
            for j in bits(used^bit):
                score+=shared[j]
            # The root is the largest index in this exchange.
            ok=score&top&((1<<(5*bisect_left(row,stack[0])))-1)
            while ok:
                low=ok&-ok
                ok^=low
                i=row[(low.bit_length()-1)//5]
                if removed[i] or required[i]&avoid or impossible[i]&used:
                    continue
                q=probes[i][0]
                if (denied>>q)&1:
                    continue
                e=required[i]
                stack.append(i)
                visit(used|e,(once&~e)|(e&~used),avoid|impossible[i],denied|neighborhood(q))
                stack.pop()
                removed[i]=1
                undo.append(i)
        for i in undo:
            removed[i]=0

    prev=0
    for i,(q,e) in enumerate(probes):
        if verbose and len(e)!=prev:
            prev=len(e)
            print("root",prev,i,nodes,strict,flush=True)
        stack.append(i)
        visit(required[i],required[i],impossible[i],neighborhood(q))
        stack.pop()
    return nodes,strict


def search(z,words,graph,seen,limit,emit,enumerate_events):
    began=perf_counter()
    k=374-z.bit_count()
    pool=mask(words)
    vals=[int(w,4) for w in words]
    position={v:i for i,v in enumerate(vals)}
    fixed=[[] for _ in range(16384)]
    for v in bits(z):
        for q in bits(closed(v)):
            fixed[q].append(v)
    live=sum(1<<i for i,v in enumerate(vals) if not fixed[v])
    n,columns=support_table(graph,live,k)
    all_sets=(1<<n)-1
    incident=[[] for _ in range(16384)]
    for j in bits(live):
        if columns[j]:
            for q in bits(closed(vals[j])):
                if q!=vals[j]:
                    incident[q].append(j)
    # Index a possible new word under every set of two to 'limit'
    # neighbors it has in at least one actual completion. Exclude codes
    # already containing that word. No assumption on their symmetry.
    by=defaultdict(list)
    for q,a in enumerate(fixed):
        if len(a)>limit or z>>q&1:
            continue
        initial=all_sets
        if q in position:
            initial ^= columns[position[q]]
        if not initial:
            continue
        scan=[(tuple(a),initial)]
        for j in incident[q]:
            col=columns[j]
            nxt=[]
            for key,which in scan:
                yes=which&col
                if yes!=which:
                    nxt.append((key,which^yes))
                if yes and len(key)<limit:
                    nxt.append((key+(vals[j],),yes))
            scan=nxt
            if not scan:
                break
        for key,which in scan:
            if len(key)>=2:
                by[tuple(sorted(key))].append(q)
    print("index",n,sorted(Counter(map(len,by)).items()),sum(map(len,by.values())),
          round(perf_counter()-began,2),flush=True)

    def possible(q):
        return set(fixed[q])|{vals[j] for j in incident[q]}|{q}

    stats=Counter()
    leads={}
    def examine(vertices,add):
        r=len(vertices)
        required=tuple(position[a] for a in vertices if a in position)
        delete=sum(1<<a for a in vertices)
        added=sum(1<<i for i in add)
        newz=(z&~delete)|(added&~pool)
        if newz in seen:
            return
        stats[r,"test"]+=1
        choices=all_sets
        for i in required:
            choices&=columns[i]
        for i in add:
            if i in position:
                choices&=~columns[position[i]]
            for j in incident[i]:
                if j not in required:
                    choices&=~columns[j]
        if choices:
            stats[r,"escape"]+=1
            c=choices&-choices
            src=z|sum(1<<v for v,col in zip(vals,columns) if col&c)
            target=(src&~delete)|added
            require(target.bit_count()==src.bit_count()==374,"escape sizes")
            require(all(closed(i)&target==1<<i for i in bits(target)),"escape")
            require(target&~pool==newz,"outside part")
            if newz not in leads:
                emit(src,target)
                leads[newz]=(src,target)

    nodes,strict=enumerate_events(by,possible,closed,limit,examine,True)
    print("finish",nodes,strict,sorted(stats.items()),len(leads),round(perf_counter()-began,2),flush=True)
    return n,leads


def run(limit,first=1,last=9,enumerate_events=circuits):
    require(2<=limit<=12 and 1<=first<=last<=9,"inputs")
    core=start(witness("Code374e.lean"))
    w,g=select(core)
    base=mask(core)
    seen,total,pool=reach(core)
    require(len(seen)==49 and total==1037118 and mask(w)==pool,"exchange family")
    output=set()
    images=set()
    ways=count=0
    def report(src,target):
        print("outside",sorted(as_words(src&~target)),sorted(as_words(target&~src)),flush=True)
    for z in sorted(seen,key=lambda n: ((base&~n).bit_count(),(n&~base).bit_count(),n)):
        if z in images:
            continue
        orbit={mask(code) for code in transformed(as_words(z),GROUP)}
        images.update(orbit)
        count+=1
        if not first<=count<=last:
            continue
        print("case",count,sorted(as_words(base&~z)),sorted(as_words(z&~base)),flush=True)
        n,leads=search(z,w,g,seen,limit,report,enumerate_events)
        require(n==(919218,15810,2400,560,240,520,72,24,24)[count-1],"case size")
        ways+=n*len(orbit)
        output.update(leads)
    require(count==9 and images==seen,"coverage")
    if first==1 and last==count:
        require(ways==total,"completions")
    print("complete",first,last,limit,ways,"external parts",len(output),flush=True)
    require(not output,"an exchange leaves the family")


if __name__=="__main__":
    run(*map(int,sys.argv[1:]))
