import sys,json,os,shutil,subprocess
exec(open('c.py').read().split('for i,q in')[0])
def proj(n,rs,files,units,claim,order):
    if only and not any(n.startswith(o) for o in only): return
    d=f'{S}/t355/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    open(d+'/m.rs','w').write(rs)
    for f,t in files.items(): open(d+'/'+f,'w').write(t)
    json.dump({"units":{u:{"language":"rust","sources":({"m.rs":{}}),"crate":{"name":"m","edition":"2021","features":[],"roots":["m::"+r for r in rr],"files":["m.rs"]}} for u,rr in units.items()}},open(d+'/click.project.json','w'))
    q=subprocess.run([f'{S}/{b}','capture'],cwd=d,capture_output=True,text=True)
    if q.returncode: print(n,'CAPTURE',' '.join((q.stdout+q.stderr).split())[:400]); return
    for f in order:
        q=subprocess.run([f'{S}/{b}','verify',f],cwd=d,capture_output=True,text=True)
        print(f'{n:8} {f:8} {claim}','ACCEPTED' if q.returncode==0 else 'refused','' if q.returncode==0 else ' '.join((q.stdout+q.stderr).split())[:420],flush=True)
R=K+"pub fn t8(x: u8) -> u8 { let e = Echo; e.keep(x) }\n"+OB
A='verifying "m.rs";\n'+G+"@B@"+I+"fn m::t8(x: u8) -> u8 { ensures result == x; }\n"
Bm='import "a.click";\nverifying "m.rs";\n@B@'+C
for t,v,cl in (('F','result == 5','FALSE'),('T','result == x','true')):
    blk=B.replace('@@',v)
    proj('imp1_'+t,R,{'a.click':A.replace('@B@',blk),'b.click':Bm.replace('@B@','').replace('@@',v)},{'v':['t8','thr']},cl+' block in A, one unit',['a.click','b.click'])
    proj('imp2_'+t,R,{'a.click':A.replace('@B@',''),'b.click':Bm.replace('@B@',blk).replace('@@',v)},{'v':['t8','thr']},cl+' block in B, one unit',['a.click','b.click'])
