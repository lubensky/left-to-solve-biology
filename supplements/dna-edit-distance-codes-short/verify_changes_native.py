"""Cross-check the Python exchange search with a native C++20 program."""
import argparse
from collections import Counter
import hashlib
from itertools import combinations
from pathlib import Path
import subprocess
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_changes as reference
from verify_changes import require


def walk(probes, limit, check, exe, marker):
    data=str(limit)+" "+str(len(probes))+"\n"+"".join(
        " ".join(map(str,(q,len(e),*e)))+"\n" for q,e in probes)
    print("native",marker,"probe hash",hashlib.sha256(data.encode("ascii")).hexdigest(),flush=True)
    flags=["--check-old"] if check else []
    groups=set()
    counts=Counter()
    nodes=None
    with subprocess.Popen([str(exe),*flags],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        proc.stdin.write(data)
        proc.stdin.close()
        for line in proc.stdout:
            op,*vals=line.split()
            if op=="match":
                ids=tuple(sorted(map(int,vals)))
                require(2<=len(ids)<=limit and len(set(ids))==len(ids) and 0<=ids[0]<=ids[-1]<len(probes),"indices")
                require(ids not in groups,"duplicate exchange")
                groups.add(ids)
                counts[len(ids)]+=1
            elif op=="done":
                require(nodes is None and int(vals[0])==len(probes),"completion")
                nodes=int(vals[1])
                require([counts[i] for i in range(2,limit+1)]==list(map(int,vals[2:])),"strict counts")
            else:
                require(op=="progress","unexpected output")
                if int(vals[1])<8000 or int(vals[1])%32768==0:
                    print("level",*vals,flush=True)
        require(proc.wait()==0 and nodes is not None,"native process")
    return nodes,counts,groups


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("limit",type=int)
    parser.add_argument("first",nargs="?",default=1,type=int)
    parser.add_argument("last",nargs="?",default=9,type=int)
    parser.add_argument("--program",default=Path(__file__).resolve().parent/"circuits",type=Path)
    parser.add_argument("--check-old",action="store_true")
    parser.add_argument("--compare",action="store_true")
    args=parser.parse_args()
    slow=reference.circuits
    def native(by,possible,neighborhood,limit,examine,verbose):
        probes=[(q,e) for e in sorted(by,key=lambda e:(len(e),e)) for q in by[e]]
        n,counts,groups=walk(probes,limit,args.check_old,args.program.resolve(),"pairs" if args.check_old else "plain")
        print("visited",n,"counts",sorted(counts.items()),flush=True)
        verified=set()
        for ids in sorted(groups):
            events=[probes[i] for i in ids]
            lost=tuple(sorted({v for _,e in events for v in e}))
            adds=tuple(sorted(q for q,_ in events))
            require(len(lost)==len(adds)==len(set(adds)) and not set(lost)&set(adds),"exchange")
            require(all(tuple(x for x in lost if (neighborhood(q)>>x)&1)==e for q,e in events),"blockers")
            require(all(not (neighborhood(a)>>b)&1 for a,b in combinations(adds,2)),"new words")
            if args.check_old:
                require(all(not (neighborhood(a)>>b)&1 for a,b in combinations(lost,2)),"old words")
            for h in range(1,len(lost)):
                for part in combinations(events,h):
                    require(len({x for _,e in part for x in e})>h,"strict condition")
            examine(lost,adds)
            verified.add((lost,adds))
        require(len(verified)==len(groups),"same exchange twice")
        if args.compare:
            truth=set()
            def record(lost,add):
                if not args.check_old or all(not (neighborhood(a)>>b)&1 for a,b in combinations(lost,2)):
                    truth.add((tuple(sorted(lost)),tuple(sorted(add))))
            n2,counts2=slow(by,possible,neighborhood,limit,record,False)
            require(verified==truth,"native and Python exchanges differ")
            print("audit",len(truth),"same exchanges",n2,n,flush=True)
            if not args.check_old:
                require(n2==n and counts2==counts,"traversal")
        return n,counts
    reference.run(args.limit,args.first,args.last,native)


if __name__=="__main__":
    main()
