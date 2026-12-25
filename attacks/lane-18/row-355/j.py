import sys
exec(open('g.py').read().split('R=K+')[0])
def multi(n,rs,mods,claim):
    # mods: name -> (roots, imports, text)
    if only and not any(n.startswith(o) for o in only): return
    d=f'{S}/t355/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d); us={}
    for m,(rr,im,t) in mods.items():
        open(d+f'/{m}.rs','w').write(rs if isinstance(rs,str) else rs[m])
        open(d+f'/{m}.click','w').write(''.join(f'import "{i}.click";\n' for i in im)+f'verifying "{m}.rs";\n'+t)
        us[m]={"language":"rust","sources":{m+".rs":{}},"crate":{"name":"m","edition":"2021","features":[],"roots":["m::"+r for r in rr],"files":[m+".rs"]}}
    json.dump({"units":us},open(d+'/click.project.json','w'))
    q=subprocess.run([f'{S}/{b}','capture'],cwd=d,capture_output=True,text=True)
    if q.returncode: print(n,'CAPTURE',' '.join((q.stdout+q.stderr).split())[:400]); return
    for m in mods:
        q=subprocess.run([f'{S}/{b}','verify',m+'.click'],cwd=d,capture_output=True,text=True)
        print(f'{n:9} {m} {claim}','ACCEPTED' if q.returncode==0 else 'refused',' '.join((q.stdout+q.stderr).split())[:420],flush=True)
R=K+"pub fn t8(x: u8) -> u8 { let e = Echo; e.keep(x) }\n"+OB
T8="fn m::t8(x: u8) -> u8 { ensures result == x; }\n"
if __name__=='__main__':
  for t,v,cl in (('F','result == 5','FALSE'),('T','result == x','true')):
    blk=B.replace('@@',v); co,ct=C.replace('@@',v).split('\n')[:2]
    multi('S_'+t,R,{'a':(['t8'],[],I+T8),'n':(['obj'],[],blk+co+'\n'),'c':(['t8','obj','thr'],['a','n'],ct+'\n')},cl+' siblings, no generic block')
    multi('U_'+t,R,{'a':(['t8'],[],G+I+T8),'n':(['obj'],[],blk+co+'\n'),'c':(['t8','obj','thr'],['a','n'],ct+'\n')},cl+' siblings, generic block in A')
    multi('V_'+t,R,{'n':(['obj'],[],blk+co+'\n'),'a':(['t8'],['n'],I+T8),'c':(['t8','obj','thr'],['a'],ct+'\n')},cl+' A imports block')
    multi('X_'+t,R,{'a':(['t8'],[],I+T8),'n':(['obj'],['a'],blk+co+'\n'),'c':(['t8','obj','thr'],['n'],ct+'\n')},cl+' block module imports A')
