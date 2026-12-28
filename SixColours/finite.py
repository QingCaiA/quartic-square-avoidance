"""Independent finite check. Standard Python, no project imports or network."""
from pathlib import Path
from itertools import combinations, permutations, product
import argparse, json

def build(n):
    assert n in (9, 13)
    edges = set()
    for k in range(0,n-1,4):
        edges.update(product((k,k+1),(k+2,k+3)))
    edges.update((x,n-1) for x in (0,1,n-5,n-4))
    if n==9: edges.update([(2,6),(2,7),(3,6)])
    else: edges.update([(2,4),(2,5),(3,4),(6,10),(6,11),(7,10),(3,11),(0,5)])
    return sorted(edges)

def inspect(n,E):
    N = [set() for _ in range(n)]
    for x,y in E:
        assert x<y<n
        N[x].add(y)
        N[y].add(x)
    P = [x for x in range(n) if max(len(N[x]&N[y]) for y in range(n) if x!=y)<3]
    L = [[y for y in range(n) if y!=x and len(N[x]&N[y])>=3] for x in range(n)]
    Q = [(a,b,c,d) for a,b,c,d in permutations(range(n),4)
         if a in N[b] and b in N[c] and c in N[d] and d in N[a]]
    cycles = [t for t in Q if t[0]==min(t) and t[1]<t[-1]]
    assert len(Q)==8*len(cycles)
    chorded = [t for t in cycles if t[0] in N[t[2]] or t[1] in N[t[3]]]
    return dict(n=n,edges=E,degrees=list(map(len,N)),poor=P,partners=L,squares=cycles,
                through=[t for t in cycles if n-1 in t],chorded=chorded)

def ids(E,t):
    return [E.index(tuple(sorted(pair))) for pair in zip(t,t[1:]+t[:1])]

def patterns(D):
    E=D["edges"]
    return ([ids(E,t) for t in D["squares"]],
            [(i,j) for i,j in combinations(range(len(E)),2) if set(E[i])&set(E[j])])

def check(D,v,q):
    rows,conflicts=patterns(D)
    assert len(v)==len(D["edges"]) and all(1<=u<=q for u in v)
    assert all(v[i]!=v[j] for i,j in conflicts)
    assert all(v[a]==v[c] or v[b]==v[d] for a,b,c,d in rows)

def local_tables():
    from collections import Counter
    # N and D include both orientations of the complementary exterior pair.
    count=Counter()
    def rows(tag,A):
        assert all(len(set(row))==len(row) for row in A)
        assert all(len(set(col))==len(col) for col in zip(*A))
        for u,v in combinations(A,2):
            for i,j in combinations(range(3),2):
                assert u[i]==v[j] or u[j]==v[i]
        count[tag]+=1
    for a,b,c in permutations(range(6),3):
        rows("N-1",[[b,c,a],[c,a,b]])
        rows("N-2",[[b,c,a],[c,a,b]])
        rows("D-1",[[c,b,a],[a,c,b]])
        rows("D-2",[[c,a,b],[b,c,a]])
        rows("I",[[a,c,b],[b,a,c]])
        rows("J",[[a,c,b],[c,b,a]])
        rows("K33",[[(a,b,c)[(i+j)%3] for j in range(3)] for i in range(3)])
    assert len(count)==7 and set(count.values())=={120}
    print("PASS Latin tables",dict(count))

def search(D,q):
    # Fix just the incident colours at a maximum degree vertex. Branch on
    # the smallest remaining list, propagating all opposite-edge equalities.
    Q,C=patterns(D)
    E=D["edges"]
    val=[0]*len(E)
    center=D["degrees"].index(max(D["degrees"]))
    inc=[i for i,e in enumerate(E) if center in e]
    if len(inc)>q:return None,0
    for j,i in enumerate(inc):val[i]=j+1
    nodes=0
    def walk():
        nonlocal nodes
        nodes+=1
        allowed=[set(range(1,q+1)) if not v else {v} for v in val]
        for i,j in C:
            if val[i]:allowed[j].discard(val[i])
            if val[j]:allowed[i].discard(val[j])
        for a,b,c,d in Q:
            for i,j,k,l in ((a,c,b,d),(b,d,a,c)):
                if allowed[i].isdisjoint(allowed[j]):
                    w=allowed[k]&allowed[l]
                    allowed[k]=w
                    allowed[l]=w.copy()
        if any(not t for t in allowed):return
        left=[i for i,v in enumerate(val) if not v]
        if not left:return val.copy()
        z=min(left,key=lambda i:(len(allowed[i]),i))
        for v in sorted(allowed[z]):
            val[z]=v
            sol=walk()
            if sol:return sol
        val[z]=0
    res=walk()
    if res:check(D,res,q)
    return res,nodes

def orientations(D):
    # Each arbitrary-palette solution induces at least one orientation.
    Q,C=patterns(D)
    good=0
    for word in product((0,1),repeat=len(Q)):
        a=list(range(len(D["edges"])))
        for row,k in zip(Q,word):
            i,j=a[row[k]],a[row[k+2]]
            if i!=j:a=[i if t==j else t for t in a]
        if all(a[i]!=a[j] for i,j in C):good+=1
    return dict(total=2**len(Q),consistent=good)

def run():
    out={}
    for n in (9,13):
        E=build(n)
        D=inspect(n,E)
        assert max(D["degrees"])==4 and D["poor"]==[n-1] and D["through"]
        if n==9:
            D["orientations"]=orientations(D)
            assert not D["orientations"]["consistent"]
            for method,I,q in (("vertex",list(range(n)),4),("edge",E,5)):
                witnesses=[]
                for i in I:
                    keep=[e for e in E if (i not in e if method=="vertex" else i!=e)]
                    v,count=search(inspect(n,keep),q)
                    assert v
                    witnesses.append(dict(remove=i,q=q,colors=[v[keep.index(e)] if e in keep else 0 for e in E],nodes=count))
                D[method]=witnesses
        else:
            none,count=search(D,5)
            assert none is None
            v,nodes=search(D,6)
            assert v
            D.update(colors=v,q5_nodes=count,q6_nodes=nodes)
        out[str(n)]=D
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--save",action="store_true")
    args=ap.parse_args()
    if not __debug__:raise RuntimeError("Enable Python assertions")
    local_tables()
    data=run()
    path=Path(__file__).with_name("finite.json")
    payload=(json.dumps(data,indent=2)+"\n").encode()
    if args.save:path.write_bytes(payload)
    if path.read_bytes()!=payload:raise RuntimeError("finite.json differs")
    for n,d in data.items():
        print("vertices",n,"edges",len(d["edges"]),"squares",len(d["squares"]),"through",len(d["through"]),
              "chorded",len(d["chorded"]),"poor",d["poor"])
    print("n=9 orientations",data["9"]["orientations"],"9 vertex deletions q=4, 15 edge deletions q=5")
    print("n=13 q=5 UNSAT nodes",data["13"]["q5_nodes"],"q=6 SAT nodes",data["13"]["q6_nodes"])
    print("PASS finite certificates")

if __name__=="__main__":main()

