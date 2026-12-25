import sys,subprocess,json,os,shutil
S='/tmp/claude-0/s/166527805484/scratchpad'; b=f'{S}/{sys.argv[1]}'
C={
'vec':('pub struct L { e: Vec<u32> }\npub fn g(x: u32) -> usize { let mut l = L { e: Vec::new() }; l.e.push(x); l.e.len() }','fn m::g(x: u32) -> usize { ensures result == 1u64; }'),
'vec2nd':('pub struct L { n: u64, e: Vec<u32> }\npub fn g(x: u32) -> usize { let mut l = L { n: 1, e: Vec::new() }; l.e.push(x); l.e.len() }','fn m::g(x: u32) -> usize { ensures result == 1u64; }'),
'plain':('pub fn g(x: u32) -> usize { let mut e = Vec::new(); e.push(x); e.len() }','fn m::g(x: u32) -> usize { ensures result == 1u64; }'),
'param':('pub struct L { e: Vec<u32> }\npub fn g(l: L) -> usize { l.e.len() }','import click::rust::vec;\nfn m::g(l: m::L) -> usize { requires vec::len(l.e) == 1u64; consumes Vec<u32>(l.e); ensures result == 1u64; }'),
'opt':('pub struct L { o: Option<u32> }\npub fn g(x: u32) -> u32 { let l = L { o: Some(x) }; match l.o { Some(y) => y, None => 0 } }','fn m::g(x: u32) -> u32 { ensures result == x; }'),
'scalar':('pub struct L { n: u32 }\npub fn g(x: u32) -> u32 { let mut l = L { n: x }; l.n = l.n / 2; l.n }','fn m::g(x: u32) -> u32 { ensures result == x / 2u32; }'),
}
for n,(r,c) in C.items():
    d=f'{S}/cx/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    open(d+'/m.rs','w').write(r+'\n'); open(d+'/m.click','w').write('verifying "m.rs";\n\n'+c+'\n')
    json.dump({"units":{"v":{"language":"rust","sources":{"m.rs":{}},"crate":{"name":"m","edition":"2021","features":[],"roots":["m::g"],"files":["m.rs"]}}}},open(d+'/click.project.json','w'))
    def r_(*a): p=subprocess.run([b,*a],cwd=d,capture_output=True,text=True); return p.returncode,(p.stdout+p.stderr)
    a=r_('capture'); v=r_('verify','m.click'); x=r_('audit','raise-lower','--keep-going','--records','rec','m.click')
    l=[q for q in x[1].splitlines() if 'facts checked' in q]
    print(n,'capture',a[0],'verify',v[0], (v[1].strip().splitlines() or [''])[-1][:110],'|',(l or ['?'])[0][19:150])
    if v[0]==0:
        e=r_('audit','expansion','--keep-going','--records','rec2','m.click'); print('   expansion',e[0],e[1].strip().splitlines()[-1][:120])
