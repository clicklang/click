#!/usr/bin/env python3
# usage: add_cases.py < bundle     "=== NN/case kind" starts a case, "--- file" starts a file in it
import sys, os, shutil
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows=dict(l.rstrip("\n").split("\t") for l in open(R+"/cases.tsv") if l.strip())
d=f=None; out={}
for l in sys.stdin:
    if l.startswith("=== "):
        _,c,k=l.split(); rows[c]=k; d=c; out[d]={}; f=None
    elif l.startswith("--- "): f=l.split()[1]; out[d][f]=""
    elif f: out[d][f]+=l
for d,fs in out.items():
    p=f"{R}/{d}"; shutil.rmtree(p,ignore_errors=True)
    for n,t in fs.items():
        q=f"{p}/{n}"; os.makedirs(os.path.dirname(q),exist_ok=True); open(q,"w").write(t)
        if n=="run.sh": os.chmod(q,0o755)
open(R+"/cases.tsv","w").writelines(f"{c}\t{k}\n" for c,k in sorted(rows.items(), key=lambda r:(int(r[0].split("/")[0]), r[0])))
print(len(out),"cases written,",len(rows),"total")
