import sys
exec(open('g.py').read().split('R=K+')[0])
def two(n,rs,ua,ub,A,Bs,claim):
    if only and not any(n.startswith(o) for o in only): return
    d=f'{S}/t355/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    unit=lambda f,rr:{"language":"rust","sources":{f:{}},"crate":{"name":"m","edition":"2021","features":[],"roots":["m::"+r for r in rr],"files":[f]}}
    open(d+'/a.rs','w').write(rs); open(d+'/b.rs','w').write(rs)
    open(d+'/a.click','w').write('verifying "a.rs";\n'+A); open(d+'/b.click','w').write('import "a.click";\nverifying "b.rs";\n'+Bs)
    json.dump({"units":{"a":unit("a.rs",ua),"b":unit("b.rs",ub)}},open(d+'/click.project.json','w'))
    q=subprocess.run([f'{S}/{b}','capture'],cwd=d,capture_output=True,text=True)
    if q.returncode: print(n,'CAPTURE',' '.join((q.stdout+q.stderr).split())[:400]); return
    for f in ('a.click','b.click'):
        q=subprocess.run([f'{S}/{b}','verify',f],cwd=d,capture_output=True,text=True)
        print(f'{n:9} {f} {claim}','ACCEPTED' if q.returncode==0 else 'refused',' '.join((q.stdout+q.stderr).split())[:420],flush=True)
R=K+"pub fn t8(x: u8) -> u8 { let e = Echo; e.keep(x) }\n"+OB
T8="fn m::t8(x: u8) -> u8 { ensures result == x; }\n"
for t,v,cl in (('F','result == 5','FALSE'),('T','result == x','true')):
    blk=B.replace('@@',v); c=C.replace('@@',v)
    two('A_'+t,R,['t8'],['t8','thr'],G+blk+I+T8,c,cl+' block+impl in A')
    two('B_'+t,R,['t8'],['t8','thr'],G+I+T8,blk+c,cl+' block in B')
    two('N_'+t,R,['t8'],['t8','thr'],blk+I+T8,c,cl+' no generic block')
    two('O_'+t,R,['t8'],['t8','thr'],G+blk+I+T8+"fn m::obj(k: &dyn m::Keep<i32>, x: i32) -> i32 { ensures 0 == 0; }\n" if 0 else G+blk+I+T8,'fn m::obj(k: &dyn m::Keep<i32>, x: i32) -> i32 { ensures 0 == 0; }\nfn m::thr(x: i32) -> i32 { ensures 0 == 0; }\n',cl+' B claims nothing')
