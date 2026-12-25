import os,subprocess,json,shutil
S='/tmp/claude-0/s/166527805484/scratchpad'; os.environ.update(CLICK_CHARON='/home/user/click/target/charon/debug/charon',RUST_MIN_STACK='33554432')
def run(n,rs,roots,cl,claim,b='cmas'):
    d=f'{S}/t355/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    open(d+'/m.rs','w').write(rs); open(d+'/m.click','w').write('verifying "m.rs";\n'+cl)
    json.dump({"units":{"v":{"language":"rust","sources":{"m.rs":{}},"crate":{"name":"m","edition":"2021","features":[],"roots":["m::"+r for r in roots],"files":["m.rs"]}}}},open(d+'/click.project.json','w'))
    r=subprocess.run([f'{S}/{b}','capture'],cwd=d,capture_output=True,text=True,timeout=300)
    if r.returncode: print(f'{n:14} CAPTURE',' '.join((r.stdout+r.stderr).split())[:600]); return
    r=subprocess.run([f'{S}/{b}','verify','m.click'],cwd=d,capture_output=True,text=True,timeout=300)
    print(f'{n:14} {claim}', 'ACCEPTED' if r.returncode==0 else 'refused','' if r.returncode==0 else ' '.join((r.stdout+r.stderr).split())[:900],flush=True)
