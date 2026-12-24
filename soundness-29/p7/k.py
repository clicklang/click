from run import *
import run
def nb(k,a='a'): return f'by {{ {inside(a,k)} }}'
near('constgen','W<3>',4,'pub enum W<const N: usize> { A([u8; N]), B }\n')
near('gen','W<u64>',16,'pub enum W<T> { A(T), B }\n'); near('gen8','W<u8>',2,'pub enum W<T> { A(T), B }\n')
near('life','W',16,"pub enum W { A(&'static u8, u64), B }\n")
case('F_fnlocal','pub fn t(b: u8) -> i32 { enum E { A(u64), B } let x = E::B; match x { E::A(_) => 0, E::B => 1 } }\npub fn u(b: u8) -> i32 { enum E { A, B } let x = E::B; match x { E::A => 0, E::B => 1 } }\n','fn t(b: u8) -> i32 { ensures result == 0; }\n')
case('F_twoinst','pub fn t(a: &mut Option<u8>, c: &mut Option<u32>, b: &mut u8) -> i32 { 1 }\n',AP+f'fn u::t(a: &mut Option<u8>, c: &mut Option<u32>, b: &mut u8) -> i32 {{ owns *a; owns *c; owns *b; ensures b != (a as (uint8 *)) + 2; }} {nb(2)}\n')
case('T_twoinst','pub fn t(a: &mut Option<u8>, c: &mut Option<u32>, b: &mut u8) -> i32 { 1 }\n',AP+f'fn u::t(a: &mut Option<u8>, c: &mut Option<u32>, b: &mut u8) -> i32 {{ owns *a; owns *c; owns *b; ensures b != (c as (uint8 *)) + 7; }} {nb(7,"c")}\n')
case('F_resswap','pub fn t(a: &mut Result<u8, u32>, c: &mut Result<u32, u8>, b: &mut u8) -> i32 { 1 }\n',AP+f'fn u::t(a: &mut Result<u8, u32>, c: &mut Result<u32, u8>, b: &mut u8) -> i32 {{ owns *a; owns *c; owns *b; ensures b != (a as (uint8 *)) + 8; }} {nb(8)}\n')
case('F_genscalar','pub fn s<T: Copy>(a: &mut Option<T>, v: Option<T>) { *a = v; }\npub fn t(a: &mut Option<u8>, c: &mut Option<u64>, v: Option<u8>, w: Option<u64>) { s(a, v); s(c, w); }\n','fn u::s<T: Copy>(a: &mut Option<T>, v: Option<T>) { owns *a; ensures *a == v; }\nfn u::t(a: &mut Option<u8>, c: &mut Option<u64>, v: Option<u8>, w: Option<u64>) { owns *a; owns *c; ensures (c as (uint8 *))[9] == old((c as (uint8 *))[9]); }\n')
case('T_genscalar','pub fn s<T: Copy>(a: &mut Option<T>, v: Option<T>) { *a = v; }\npub fn t(a: &mut Option<u8>, c: &mut Option<u64>, v: Option<u8>, w: Option<u64>) { s(a, v); s(c, w); }\n','fn u::s<T: Copy>(a: &mut Option<T>, v: Option<T>) { owns *a; ensures *a == v; }\nfn u::t(a: &mut Option<u8>, c: &mut Option<u64>, v: Option<u8>, w: Option<u64>) { owns *a; owns *c; ensures *a == v; ensures *c == w; }\n')
case('F_shadowopt','pub enum Option<T> { None, Some(T), Two(T, T) }\npub fn t(a: &mut Option<u8>, b: &mut u8) -> i32 { 1 }\n',AP+f'fn t(a: &mut Option<u8>, b: &mut u8) -> i32 {{ owns *a; owns *b; ensures b != (a as (uint8 *)) + 3; }} {nb(3)}\n')
case('F_shadowopt2','pub enum Option { None, Some(u64) }\npub fn t(a: &mut Option, c: &mut std::option::Option<u8>, b: &mut u8) -> i32 { 1 }\n',AP+f'fn t(a: &mut Option, c: &mut Option<u8>, b: &mut u8) -> i32 {{ owns *a; owns *c; owns *b; ensures b != (c as (uint8 *)) + 2; }} {nb(2,"c")}\n')
case('F_theorem','pub fn t(a: &mut Option<u8>, b: &mut Option<u8>) -> i32 { 1 }\n','theorem st<T>(p: T*) { ensures address(p + 1) == address(p) + 8u64; }\nfn u::t(a: &mut Option<u8>, b: &mut Option<u8>) -> i32 { views *a; }\n')
for n,ty,pre in (('ou8','Option<u8>',''),('vec','Vec<u8>',''),('u16','u16',''),('big','Big','pub enum Big { A(u64,u64,u64,u64,u64,u64,u64,u64), B }\n'),('two','Two','pub enum Two { A, B }\n')):
  u='' if pre else 'u::'
  case('F_thuse'+n,pre+f'pub fn t(a: &mut {ty}) -> i32 {{ 1 }}\n',f'theorem st<T>(p: T*) {{ ensures address(p + 1) == address(p) + 8u64; }}\nfn {u}t(a: &mut {ty}) -> i32 {{ owns *a; ensures address(a) + 8u64 == address(a) + sizeof({ty}); }} by {{ apply(st(a)); step_until(function.exit); close(); }}\n')
if __name__=='__main__': main()
