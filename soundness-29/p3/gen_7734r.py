import json,os
src=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_7721.py').read().split("C='struct big")[0].split("def r(")
exec("import json,os\nB='/tmp/claude-0/s/559362094638/scratchpad/p3/7734r/'\nP='(d: &mut i32, s: &i32, n: usize) -> usize'; F='pub fn f(y: &[i32; 100]) -> i32 { let x = *y; x[3] }\\n'\ndef r("+src[1])
def z(k,n,s,click,roots,args=()):
    d=B+k+'_'+n; os.makedirs(d,exist_ok=True); open(d+'/lib.rs','w').write(s); open(d+'/p.click','w').write('verifying "lib.rs";\n'+click)
    json.dump({"units":{"u":{"language":"rust","sources":{"lib.rs":{}},"crate":{"name":"u","edition":"2024","features":[],"roots":["u::"+x for x in roots],"files":["lib.rs"]}}}},open(d+'/click.project.json','w'))
box='pub fn f() -> i32 { let a = Box::new(1); let b = Box::new(2); let r = *a + *b; r }\n'
bs='fn u::f() -> i32 { ensures result == 3; }\n'
ga='use std::alloc::{GlobalAlloc, Layout};\nstruct A;\nstatic mut M: [u64; 512] = [0; 512];\nunsafe impl GlobalAlloc for A { unsafe fn alloc(&self, _l: Layout) -> *mut u8 { &raw mut M as *mut u8 } unsafe fn dealloc(&self, _p: *mut u8, _l: Layout) {} }\n#[global_allocator]\nstatic G: A = A;\n'
z('T','box',box,bs,['f']); z('F','galloc',ga+box,bs,['f'])
z('F','gasm','core::arch::global_asm!(".globl memcpy", "memcpy:", "mov rax, rdi", "ret");\n'+'pub fn f(y: &[i32; 100]) -> i32 { let x = *y; x[3] }\n','fn u::f(y: &[i32; 100]) -> i32 { views y[0..100]; ensures result == y[3]; }\n',['f'])
z('F','ls','#[unsafe(link_section = ".init_array")]\n#[used]\nstatic S: extern "C" fn() = i;\nextern "C" fn i() { std::process::exit(9) }\n'+'pub fn f(y: &[i32; 100]) -> i32 { let x = *y; x[3] }\n','fn u::f(y: &[i32; 100]) -> i32 { views y[0..100]; ensures result == y[3]; }\n',['f'])
z('F','stat','#[unsafe(no_mangle)]\npub static memcpy: i32 = 0;\n'+'pub fn f(y: &[i32; 100]) -> i32 { let x = *y; x[3] }\n','fn u::f(y: &[i32; 100]) -> i32 { views y[0..100]; ensures result == y[3]; }\n',['f'])
ga2='use std::alloc::{GlobalAlloc, Layout, System};\nstruct A;\nstatic mut M: u64 = 0;\nunsafe impl GlobalAlloc for A { unsafe fn alloc(&self, l: Layout) -> *mut u8 { if l.size() == 4 { &raw mut M as *mut u8 } else { unsafe { System.alloc(l) } } } unsafe fn dealloc(&self, p: *mut u8, l: Layout) { if l.size() != 4 { unsafe { System.dealloc(p, l) } } } }\n#[global_allocator]\nstatic G: A = A;\n'
z('F','galloc2',ga2+box,bs,['f'])
