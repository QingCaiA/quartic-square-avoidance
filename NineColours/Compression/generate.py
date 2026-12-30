"""Based on PAIR13 and BUFFER. Rooted domain rebuilt without any peeling filter. Generate the finite direction certificates.
Python 3.11+ and Node.js, no third-party packages. Pass --write to replace certificate files.
Without --write, compare all data with the shipped copy."""
from pathlib import Path
from itertools import combinations,product,permutations
from collections import defaultdict,Counter
import sys,gzip,json
ROOT=Path(__file__).resolve().parent
def normal(E):
    # Skeleton invariant up to permuting the three neighbours on each
    # side. Outside vertices are independent in a skeleton unless one of
    # them was already a neighbour, so record their neighbourhood multiset.
    N=adj(E)
    A=N[0]-{1};B=N[1]-{0};core=A|B|{0,1}
    assert all(v in core or u in core for u,v in E)
    def signatures():
        for f in permutations(A):
            I={v:i+2 for i,v in enumerate(f)}
            I[0]=0;I[1]=1
            for h in permutations(B-A):
                D={**I,**{v:i+5 for i,v in enumerate(h)}}
                yield (tuple(sorted(edge(D[v],D[u]) for u,v in E if u in core and v in core)),
                      tuple(sorted(tuple(sorted(D[u]for u in N[v]))for v in N if v not in core)))
    return min(signatures())
def candidates(p,q):
    A=[2,3,4]
    # All possible partial identifications between B and A.
    for tag in product((None,*A),repeat=3):
        B=[i+5 if w is None else w for i,w in enumerate(tag)]
        if len(set(B))<3 or any(x==y for x,y in zip(A,B)):continue
        Ed={(0,1)}|{(0,u) for u in A}|{(1,u) for u in B}|{edge(x,y) for x,y in zip(A,B)}
        for U in combinations(list(combinations(A,2)),p-3):
            for W in combinations(list(combinations(B,2)),q-3):
                needs=[(0,x,y) for x,y in U]+[(1,x,y) for x,y in W]
                def generate(E,i):
                    V=sorted(set().union(*E))
                    if max(Counter(a for r in E for a in r).values())>4:return
                    N=adj(E);F=faces(N)
                    if any(len(N[u]&N[v])>2 for u,v in combinations(V,2)):return
                    if len(N[0])!=4 or len(N[1])!=4:return
                    if i==len(needs):
                        if any(sum(x in a for a in F)!=d for x,d in [(0,p),(1,q)]):return
                        yield E
                        return
                    root,x,y=needs[i]
                    W=(N[x]&N[y])-{root}
                    if W:yield from generate(E,i+1);return
                    for z in V+[max(V)+1]:
                        if z in (x,y,root):continue
                        yield from generate(E|{edge(x,z),edge(y,z)},i+1)
                yield from generate(Ed,0)


def roots(p,q):
 # One representative per rooted skeleton. D is labelled as in PAIR13.
 roots={}
 for H in candidates(p,q):
  cert=normal(H)
  roots[cert]=min(roots.get(cert,tuple(sorted(H))),tuple(sorted(H)))
 if (p,q)==(6,4):
  D=[(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(3,6),(4,7),
     (2,8),(3,8),(3,9),(4,9),(2,10),(4,10),(5,7),(6,7)]
  assert normal(D) in roots
  roots[normal(D)]=tuple(sorted(D))
 return [roots[k] for k in sorted(roots)]
def hosts(p,q,base):
 a,b=p,q
 seen=set()
 for raw in base:
  B=set(raw)
  N=adj(B)
  cap={i:4-len(J)for i,J in N.items()}
  def extend(S,H):
   if not S:
    yield tuple(sorted(B|H))
    return
   u,*tail=S
   choices=[v for v in tail if cap[v]and (u,v)not in B]
   for k in range(min(cap[u],len(choices))+1):
    for W in combinations(choices,k):
     for v in W:cap[v]-=1
     yield from extend(tail,H|{(u,v)for v in W})
     for v in W:cap[v]+=1
  for E in extend(sorted(i for i in cap if cap[i]),set()):
   if E in seen:continue
   seen.add(E)
   R=adj(E);F=faces(R)
   if any(len(i&j)>2 for i,j in combinations(R.values(),2)):continue
   if tuple(sum(u in f for f in F)for u in (0,1))!=(a,b):continue
   assert all(2<=len(u)<=4 for u in R.values())
   assert not any(len(R[i])==len(R[j])==2 for i,j in E)
   yield E,R

def edge(a,b):return (a,b) if a<b else (b,a)
def cycle(f):return tuple(edge(f[i-1],f[i]) for i in range(4))
def sides(f):
 a,b,c,d=cycle(f)
 return ((a,c),(b,d))
def adj(E):
 N=defaultdict(set)
 for a,b in E:N[a].add(b);N[b].add(a)
 return dict(N)
def faces(N):
 return [(a,b,c,d) for a,J in N.items() for b in J if b>a for c in N[b] if c>a for d in J&N[c] if d>b]
def desc(E,N):
 J={a for a,z in N.items() if len(z)<4}
 K=tuple(sorted(a for a in J if len(N[a])==2))
 G=[e for e in E if set(e)<=J]
 A=[p for p in combinations(sorted(J),2)if len(N[p[0]]&N[p[1]])==1 and not N[p[0]]&N[p[1]]&{0,1}]
 F=faces(N)
 V=Counter(v for f in F for v in f)
 L=Counter(e for f in F for e in cycle(f))
 U=[]
 for a,b in A:
  c,=N[a]&N[b]
  U.append(((a,c,b),(edge(a,c),edge(c,b))))
 U.extend(((a,b),((a,b),))for a,b in G)
 R=[];P=[]
 def rec(i):
  if i==len(U):
   yield E,K,tuple(R),tuple(P)
   return
  yield from rec(i+1)
  vs,es=U[i]
  V.update(vs);L.update(es)
  if max(V.values())<=6 and max(L.values())<=3:
   X=P if i<len(A) else R
   X.append((vs[0],vs[-1]))
   yield from rec(i+1)
   X.pop()
  V.subtract(vs);L.subtract(es)
 if max(L.values())<=3:
  yield from rec(0)
def basic(E,K,G,A,T,Z):
 N=adj(E);J=adj(Z);R=set(G);O=adj(T)
 if any(sum(w in O.get(z,())for z in J[a] for w in J[b])!=1 for a,b in G):return False
 for z,P in J.items():
  if z<16:continue
  if len(P)+(z in O)>4:return False
  if any(len(v&P)>2 for v in N.values()):return False
  for u,v in combinations(sorted(P),2):
   if N[u]&N[v] and ((u,v)not in A or len(J[u]&J[v])>1):return False
  for w in O.get(z,()):
   for a in P:
    for b in N[a]&J[w]:
     if edge(a,b) not in R:return False
     if len(N[a]&J[w])>=2:return False
 return True
def charts(data):
 E,K,G,A=data
 N=adj(E)
 # one or two exit slots
 caps={a:1+(a in K)for a in N if len(N[a])<4}
 ids={v:16+k for k,v in enumerate((a,i)for a in sorted(caps)for i in range(caps[a]))}
 EQ={tuple([a]+list(N[a]&N[b])+[b])for a,b in A}
 assert all(len(e)==3 for e in EQ)
 # normalize 2 exits by first occ used.
 slots=[v for p in (A+G)for v in p]
 moves=[i for i,a in enumerate(slots)if a in K and a in slots[:i]]
 seen=set()
 for vals in product((0,1),repeat=len(moves)):
  s=dict(zip(moves,vals))
  idx=[ids[v,s.get(i,0)]for i,v in enumerate(slots)]
  d={x:x for x in ids.values()}
  for r in range(0,2*len(A),2):
   a,b=d[idx[r]],d[idx[r+1]]
   if a!=b:
    for k in d:
     if d[k]==max(a,b):d[k]=min(a,b)
  if any(d[ids[v,0]]==d[ids[v,1]]for v in K):continue
  stubs=tuple((v,d[u])for (v,i),u in ids.items())
  if any(stubs.count(e)!=1 for e in stubs):continue
  W=tuple(edge(d[idx[i]],d[idx[i+1]]) for i in range(2*len(A),len(idx),2))
  if any(a==b for a,b in W):continue
  Out=tuple(sorted(set(W)))
  if (stubs,Out) in seen:continue
  seen.add((stubs,Out))
  if not basic(E,K,G,A,Out,stubs):continue
  yield E,stubs,Out,K
def structural(Q):
 E,Z,T,K=Q; N=adj(E+Z+T);I=adj(E)
 qs=sorted(f for f in faces(N)if min(f)<16 and any(b<16 for a,b in cycle(f)))
 piv=sorted(f for f in qs if max(f)<16)
 D=[f for f in qs if sum(a>=16 for a in f)==1]
 X=[f for f in qs if sum(a>=16 for a in f)==2]
 assert len(X)+len(D)+len(piv)==len(qs)
 # forced distinct exterior vertices. Under further identifications,
 # two neighbours of the same internal point cannot acquire a new common outer point.
 W=set().union(*Z)-I.keys()
 out={z:{v for v in N[z]if v<16} for z in W}
 def sep(z,w):
  if len(out[z]|out[w])+int(bool((N[z]|N[w])&W))>4:return True
  if w in N[z] or out[z]&out[w]:return True
  if any(I[a]&I[b] for a in out[z] for b in out[w]):return True
  # forced third common neighbour: two edges from z,w by way of same exterior vertex.
  if any(v>=16 and (v in N[z] and v in N[w]) and any(a in N[d] and b in N[d] for a in out[z]for b in out[w]for d in out[v]) for v in W):return True
  return False
 apart={z:sum(1<<w for w in W if w!=z and sep(z,w)) for z in W}
 return X,D,piv,apart
def search(Q,info,M,limit,bound,short=False):
 E,Z,T,K=Q; X,D,P,apart=info
 # groups described by their used edge bitset, inner vertices, outer vertices,
 # allowed other outer vertices, fixed source (vertex mask, incident inner mask).
 e2=E+Z+T;B={e:1<<i for i,e in enumerate(e2)}
 vis={e:1<<e[0]|1<<e[1] for e in e2}
 pins=set(M)|set(T)
 def slot(e):
  i=vis[e]&65535;w=vis[e]>>16
  cut=(-1 if not w else (apart[e[1]] if i else 0))
  # 5th field is fixed edge's vertex mask, 6th field if an outward stub is not marked
  return B[e],i,w<<16,cut,(vis[e] if e in pins else 0),(e not in pins and bool(w))
 initial={e:slot(e) for e in e2}
 def opts(f):
  sides0=sides(f)
  return sorted((initial[a],initial[b],i)for i,(a,b) in enumerate(sides0) if not (a in pins and b in pins) and not (a in pins and b in Z or b in pins and a in Z))
 Qs=[opts(f) for f in X+D+P]
 if not all(Qs):return None
 # prefer stub equality over fixed edges
 for o in Qs:o.sort(key=lambda pair:bool(pair[0][4] or pair[1][4]))
 fixed=[initial[e]for e in M]

 cap={z:4-n for z,n in Counter(z for v,z in Z).items()}

 def demand(v,pinned):
  # Internal contacts and named marked stubs at the same symbol.
  used={r[4] for r in pinned if (r[1]|(r[2] if r[4]&65535 else 0))&v}
  costs=len(used)+sum(k for z,k in cap.items() if v&(1<<z))
  # T edges between two group ends occur at both ends, and may
  # already have been counted among the borrowed sources too.
  return costs-sum(1+(vis[t] in used) for t in T if v&vis[t]==vis[t])
 def budget(gs):
  pinned=fixed+[g for g in gs if g[4]]
  nodes=[u[1]|u[2] for u in gs if not u[4]]
  costs=[demand(v,pinned) for v in nodes]
  if all(c+i<=bound for i,c in enumerate(sorted(costs,reverse=True))):return True
  # Remove a group if it can be installed last among all still here.
  want=set(range(len(nodes)))
  while want:
   for i in want:
    if costs[i]+sum(bool(nodes[j]&nodes[i]) for j in want)-1<=bound:break
   else:return False
   want.remove(i)
  return True
 def diff(a,b):
  if not a&b:return False
  if (a|b)&65535:return True
  if a==b:return False
  u=a&~b
  return bool(apart[u.bit_length()-1] & (b&~a))
 visits=0
 def step(h,gs,code):
  nonlocal visits
  visits+=1
  if short and visits>250:raise Cutoff
  if h==len(X)+len(D) and all(sum(z in t for t in T)<=k for z,k in cap.items()):
   # A group containing a free stub will never acquire a source.
   # Adding an outer symbol subtracts at most its own T incidences.
   for g in gs:
    if g[5] and demand(g[1]|g[2],fixed)>bound:return None
  if h==len(Qs):return code if budget(gs) else None
  for a,b,i in Qs[h]:
   u,v=a,b
   for g in gs:
    if a[0]&g[0]:u=g
    if b[0]&g[0]:v=g
   if u is v:
    y=step(h+1,gs,code*2+i)
    if y is not None:return y
    continue
   if u[1]&v[1] or u[2]&~v[3] or u[4] and v[4] or (u[4] or v[4]) and (u[5] or v[5]):continue
   em=u[0]|v[0]
   if em.bit_count()>limit:continue
   ii=u[1]|v[1];ref=u[4]|v[4]
   if ref and any(o[4] and ii&o[1] and not em&o[0] and not diff(ref,o[4]) for o in gs+fixed):continue
   fresh=(em,ii,u[2]|v[2],u[3]&v[3],ref,u[5] or v[5])
   y=step(h+1,[g for g in gs if g is not u and g is not v]+[fresh],code*2+i)
   if y is not None:return y
  return None
 return step(0,[],0)



class Cutoff(Exception):pass

def cheap(Q,info,M,w):
 # Replay the provisional word against the nine-colour budget
 # before deciding whether to look for a new one. This initial test
 # omits extra deductions for outside targets.
 E,Z,T,K=Q
 pins=set(M)|set(T)
 groups=[]
 for f in reversed(sum(info[:3],[])):
  a,b=sides(f)[w%2];w//=2
  a,b=sorted([a,b])
  hit=[s for s in groups if a in s or b in s]
  groups=[s for s in groups if a not in s and b not in s]+[{a,b}.union(*hit)]
 marked={e:set(e)for e in pins}
 free=[]
 for B in groups:
  fixed=B&pins
  if fixed:
   e,=fixed
   marked[e].update(*B)
  else:free.append(set().union(*B))
 cap={z:4-n for z,n in Counter(z for i,z in Z).items()}
 weights=[]
 for W in free:
  inside={e for e in T if e[0]in W and e[1]in W}
  old={e for e,V in marked.items() if not V.isdisjoint(W) and
       (e in M or any(i in V and i<16 for i in W))}
  raw=len(old|inside)+sum(max(0,k-sum(z in e for e in inside))for z,k in cap.items() if z in W)
  weights.append(raw+sum(not V.isdisjoint(W)for V in free)-1)
 while free:
  i=weights.index(min(weights))
  if weights.pop(i)>8:return False
  W=free.pop(i)
  for j,V in enumerate(free):
   if W&V:weights[j]-=1
 return True

def problem(Q,info,M):
 H,Z,T,K=Q;E=H+Z+T
 b={e:i for i,e in enumerate(E)}
 pins=set(M)|set(T)
 X,D,F,apart=info
 assert max([0]+list(apart))<31 and len(E)<64 and len(X+D+F)<31
 L=[(z,w)for z,K in apart.items()for w in apart if w>z and K&(1<<w)]
 return [[u,v,int((u,v)in pins)]for u,v in E],len(T),[
   [b[e]for e in cycle(f)]+[int(f in X and sides(f)[1][1] in T)] for f in X+D+F],L,8

def fallback(tasks):
 if not tasks:return
 import subprocess
 # A local search accelerator only. Verification needs no Node or solver.
 payload=json.dumps([p for p,out,i in tasks],separators=(',',':'))
 result=subprocess.run(['node',str(ROOT/'directions.js')],input=payload,
    text=True,encoding='utf8',capture_output=True,check=True)
 words=json.loads(result.stdout)
 for w,(_,out,i) in zip(words,tasks,strict=True):
  assert type(w)==int and w>=0
  out[i]=w
 tasks.clear()

def build(label):
 p,q=map(int,label)
 bases=roots(p,q)
 data=[];cnt=Counter();tasks=[]
 cnt['roots']=len(bases)
 for E,N in hosts(p,q,bases):
  rows={};cnt['inside']+=1
  for ds in desc(E,N):
   for Q in charts(ds):
    _,Z,T,K=Q
    info=structural(Q)
    assert len(info[0])==len(ds[2]) and len(info[1])==len(ds[3])
    key=(tuple(w for a,w in Z),T)
    assert key not in rows
    cnt['records']+=1
    out=[]
    for M in product(*[[e for e in Z if e[0]==k]for k in K]):
     # Preserve the easy words of the preliminary 11-colour search.
     for limit in (4,5,32):
      code=search(Q,info,M,limit,10)
      if code is not None:break
     assert code is not None
     if not cheap(Q,info,M,code):
      cnt['retry']+=1
      try:code=search(Q,info,M,32,8,True)
      except Cutoff:code=None
      if code is None or not cheap(Q,info,M,code):
       cnt['full']+=1
       tasks.append((problem(Q,info,M),out,len(out)))
     out.append(code)
     cnt['marks']+=1
     if len(tasks)>=4096:fallback(tasks)
    rows[key]=out
  data.append([E,[[s,t,out] for (s,t),out in sorted(rows.items())]])
  if cnt['inside']%500==0:print(label,cnt,flush=True)
 fallback(tasks)
 data.sort()
 payload=json.dumps([bases,data],separators=(',',':')).encode()
 path=ROOT/'cases'/('set'+label+'.gz')
 if '--write' in sys.argv:path.write_bytes(gzip.compress(payload,compresslevel=5,mtime=0))
 assert gzip.decompress(path.read_bytes())==payload
 print(label,dict(cnt),flush=True)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions required')
 for t in [a for a in sys.argv[1:] if a!='--write']or ('64','66','65','55'):build(t)
