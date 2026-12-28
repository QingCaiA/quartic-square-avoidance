"""Validate the R76 six-colour bundle offline, with optional isolated Lean rebuild."""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,re,subprocess,sys
root=Path(__file__).resolve().parent
L=root/"Lean"
if not __debug__:raise SystemExit("Assertions must be enabled")
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def txt(path):return path.read_text(encoding="utf8")
def manifest():
    expected={}
    for line in txt(root/"清单.sha256").splitlines():
        h,k=line.split("  ",1)
        assert k not in expected and re.fullmatch("[0-9a-f]{64}",h)
        expected[k]=h
    actual={p.relative_to(root).as_posix():sha(p) for p in root.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts and not
            (p.parent==root and (p.name=="清单.sha256" or p.name.endswith((".zip",".zip.sha256"))))}
    assert actual==expected,[k for k in actual.keys()|expected.keys() if actual.get(k)!=expected.get(k)]
    print("PASS manifest",len(actual))
def run(name):
    p=subprocess.run([sys.executable,"-B","-X","utf8",str(root/name)],cwd=root,
                      capture_output=True,encoding="utf-8")
    assert p.returncode==0,(name,p.returncode,p.stderr,p.stdout)
    return p.stdout
def tables():
    t=json.loads((root/"finite.json").read_bytes())
    for n,name in ((9,"SixPinNine"),(13,"SixOnRing")):
        d=t[str(n)]
        E=d["edges"]
        b=txt(L/"Quartic"/(name+".lean"))
        body=b.split("def listed",1)[1].split("theorem edges",1)[0]
        assert [[int(x),int(y)] for x,y in re.findall(r"\(x = (\d+) ∧ y = (\d+)\)",body)]==E
        def pack(vals):
            v=[0]*n
            for (x,y),c in zip(E,vals):
                v[x]+=c*8**y
                v[y]+=c*8**x
            return v
        rows=pack(d.get("colors",[1]*len(E)))
        lines=b.split("def line",1)[1].split("def digit",1)[0].split(":=",1)[1]
        assert list(map(int,re.findall(r"\b\d+\b",re.sub(r"if x.val = \d+ then","",lines))))==rows
        if n==9:
            for group,file,fn in [("vertex","SixDelete","vr"),("edge","SixMinimal","er")]:
                src=txt(L/"Quartic"/(file+".lean"))
                codes=src.split("def "+fn+" ",1)[1].split(":=",1)[1].split("noncomputable def",1)[0]
                codes=re.sub(r"if [ak].val = \d+ then","",codes)
                assert list(map(int,re.findall(r"\b\d+\b",codes)))==[
                         v for item in d[group] for v in pack(item["colors"])]
                assert [item["remove"] for item in d[group]]==(list(range(9)) if group=="vertex" else E)
                if group=="edge":
                    edges=src.split("def atEdge",1)[1].split("def remove",1)[0]
                    assert [[int(x),int(y)] for x,y in re.findall(r"\((\d+),(\d+)\)",edges)]==E
    print("PASS all numerical rows, edge lists, colour and deletion tables")
def formal():
    raw=txt(L/"verification"/"formal.log")
    log=txt(L/"verification"/"check.txt")
    assert "Windows Job Object memory cap 4 GiB" in raw and raw.endswith("exit 0\n")
    assert log in raw and log.endswith("PASS all checks\n")
    assert not re.search("PANIC|uncaught exception|warning:|error:",log)
    assert "version 4.19.0," in log and "6caaee842e94" in log
    assert "PASS fresh compilation" in log and "PASS final pin and clean status checks" in log
    lock=json.loads((L/"sources.json").read_bytes())
    assert lock["parent"]=="A-R76-NEON-20261228-04" and lock["parent_modules"]==104
    assert "Source lock SHA-256 "+sha(L/"sources.json") in log
    for k,v in lock["sha256"].items():
        assert v==sha(L/k) and f"{v}  {k}\n" in log,k
    pkgs=json.loads((L/"lake-manifest.json").read_bytes())["packages"]
    assert len(pkgs)==9
    for p in pkgs:
        assert p["name"]+"\n"+p["rev"]+"\nexit 0\nexit 0" in log
        assert log.count(p["rev"]+"\nexit 0\n")>=2
    calls=re.findall(r"^\$ lean -j1 -DwarningAsError=true -o \$BUILD/(\S+)\.olean (\S+)\.lean$",log,re.M)
    order=[a.replace("/",".") for a,b in calls if a==b]
    files={p.relative_to(L).with_suffix("").as_posix().replace("/","."):p
           for p in [L/"Quartic.lean",*(L/"Quartic").glob("*.lean")]}
    assert len(order)==len(calls)==len(files)==138 and set(order)==set(files)
    assert re.findall(r"^exit (\S+)$",log,re.M)==["0"]*(1+36+len(files)+2)
    for m,p in files.items():
        v=txt(p)
        for d in re.findall(r"^import (Quartic\.\w+)",v,re.M):assert order.index(d)<order.index(m)
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|ofReduce\w*|implemented_by|extern|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler)\b",v),m
    replay=Counter(re.findall(r"^REPLAY-ROW\|([^|]+)\|([^\n]+)$",log,re.M))
    rows=re.findall(r"^AX-ROW\|([^|]+)\|([^|]+)\|([^|]+)\|#\[(.*?)\]$",log,re.M)
    assert Counter((m,u) for m,u,_,_ in rows)==replay
    modules={m:int(n) for m,n in re.findall(r"^(Quartic\S*)  (\d+) declarations$",log,re.M)}
    assert modules=={m:sum(v==m for v,_,_,_ in rows) for m in files}
    names={}; union=set()
    for m,u,k,z in rows:
        assert k in ("theorem","other")
        axioms=set(z.split(", ")) if z else set()
        union.update(axioms)
        if u in names:assert names[u][1:]==(k,axioms) and k=="theorem"
        names[u]=(m,k,axioms)
    assert union=={"propext","Classical.choice","Quot.sound"}
    repeats=len(rows)-len(names)
    thms=sum(k=="theorem" for _,k,_ in names.values())
    assert f"{len(rows)} entries, {repeats} identical repeats" in log
    assert f"PASS kernel replay, {len(files)} modules, {len(names)} declarations, {thms} theorem declarations" in log
    assert f"PASS transitive axiom audit for {len(names)} declarations" in log
    safety=int(re.search(r"PASS transitive safety check of (\d+) kernel constants",log)[1])
    assert safety>=len(names)
    pub=re.findall(r"^#print axioms (\S+)",txt(L/"Audit.lean"),re.M)
    bodies=re.findall(r"^theorem (\S+?)(?:\.\{[^}\n]*\})? :",log,re.M)
    assert len(set(pub))==len(pub)==lock["public"] and Counter(pub)==Counter(bodies)
    assert all(names[u][1]=="theorem" and "'"+u+"'" in log for u in pub)
    for n in ("six","through","classify","nine","optimum","optimumThrough","optimumLocal","zero",
              "PinNine.result","PinNine.minimal","PinNine.deletePoint","OnRing.result","OnRing.noFive"):
        assert "Quartic.Six."+n in pub
    new=set(lock["new_modules"])
    assert new=={m for m in order if m.startswith("Quartic.Six")}
    print("PASS modules/public theorems/physical entries/repeats/declarations/theorems",
          len(files),len(pub),len(rows),repeats,len(names),thms)
    print("PASS new modules/public theorems/declarations/theorems",len(new),
          sum(names[u][0] in new for u in pub),sum(m in new for m,_,_ in names.values()),
          sum(m in new and k=="theorem" for m,k,_ in names.values()))
    print("PASS dependency safety",safety,"axioms",sorted(union))
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--lean",action="store_true")
    ap.add_argument("--bin",type=Path)
    ap.add_argument("--packages",type=Path)
    a=ap.parse_args()
    manifest()
    formal()
    tables()
    out=run("finite.py")+run("stress.py")
    assert out.splitlines()==txt(root/"计算回执.txt").splitlines()
    print(out,end="")
    if a.lean:
        if not a.bin or not a.packages:ap.error("Missing --bin or --packages")
        subprocess.run([sys.executable,"-B","-X","utf8",L/"verify_limited.py","--bin",a.bin.resolve(),
                        "--packages",a.packages.resolve()],cwd=L,check=True)
        manifest()
    print("PASS complete bundle")
if __name__=="__main__":main()

