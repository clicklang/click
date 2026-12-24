from run import *
import run
big='pub enum Big { A(u64,u64,u64,u64,u64,u64,u64,u64), B }\n'
# generic T
for k in (4,8,40):
  case(f'F_gen{k}','pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\npub fn u(a: &mut u32, v: u32) { t(a, v); }\n',f'fn u::t<T: Copy>(a: &mut T, v: T) {{ owns *a; requires {k}u64 < sizeof(T); ensures (a as (uint8 *))[{k}] == old((a as (uint8 *))[{k}]); }}\nfn u::u(a: &mut u32, v: u32) {{ owns *a; }}\n')
  case(f'F_optT{k}','pub fn t<T: Copy>(a: &mut Option<T>, v: Option<T>) { *a = v; }\n',f'fn u::t<T: Copy>(a: &mut Option<T>, v: Option<T>) {{ owns *a; requires {k}u64 < sizeof(Option<T>); ensures (a as (uint8 *))[{k}] == old((a as (uint8 *))[{k}]); }}\n')
# call that stores
case('F_bigcall',big+'pub fn s(a: &mut Big, v: Big) { *a = v; }\npub fn t(a: &mut Big, v: Big) { s(a, v); }\n','fn s(a: &mut Big, v: Big) { owns *a; ensures *a == v; }\nfn t(a: &mut Big, v: Big) { owns *a; requires sizeof(Big) == 72u64; ensures (a as (uint8 *))[40] == old((a as (uint8 *))[40]); }\n')
# contradiction: read of whole after byte equal?  derive result
case('F_bigret',big+'pub fn t(a: &mut Big, v: Big) -> i32 { *a = v; 1 }\n','fn t(a: &mut Big, v: Big) -> i32 { owns *a; requires sizeof(Big) == 72u64; requires (a as (uint8 *))[40] == 5u8; ensures (a as (uint8 *))[40] == 5u8; ensures result == 1; }\n')
# struct with Big field; true programs
case('T_bigfieldread',big+'pub struct H { pub v: Big, pub n: u64 }\npub fn t(h: &H) -> u64 { h.n }\n','fn t(h: &H) -> u64 { views *h; ensures result == h.n; }\n')
case('T_bigfieldn',big+'pub struct H { pub v: Big, pub n: u64 }\npub fn t(h: &mut H, x: u64) { h.n = x; }\n','fn t(h: &mut H, x: u64) { owns *h; ensures h.n == x; }\n')
case('T_bigfieldset',big+'pub struct H { pub v: Big, pub n: u64 }\npub fn t(h: &mut H, v: Big) { h.v = v; }\n','fn t(h: &mut H, v: Big) { owns *h; ensures h.n == old(h.n); }\n')
case('F_bigfieldset',big+'#[repr(C)]\npub struct H { pub v: Big, pub n: u64 }\npub fn t(h: &mut H, v: Big) { h.v = v; }\n','fn t(h: &mut H, v: Big) { owns *h; requires sizeof(Big) == 72u64; ensures (h as (uint8 *))[40] == old((h as (uint8 *))[40]); }\n')
case('T_bigfieldset2',big+'#[repr(C)]\npub struct H { pub v: Big, pub n: u64 }\npub fn t(h: &mut H, v: Big) { h.v = v; }\n','fn t(h: &mut H, v: Big) { owns *h; requires sizeof(Big) == 72u64; ensures h.n == old(h.n); }\n')
case('T_onepair','pub enum One { A }\npub struct H { pub v: One, pub n: u64 }\npub fn t(h: &H) -> u64 { h.n }\n','fn t(h: &H) -> u64 { views *h; ensures result == h.n; }\n')
case('T_twobig',big+'pub fn t(a: &mut Big, b: &mut u32, v: Big) { *a = v; }\n','fn t(a: &mut Big, b: &mut u32, v: Big) { owns *a; owns *b; ensures *b == old(*b); }\n')
case('T_boxbig',big+'pub fn t(a: &mut Big, b: &mut Big) { let x = *a; *a = *b; *b = x; }\n'.replace('pub enum','#[derive(Clone,Copy)]\npub enum'),'fn t(a: &mut Big, b: &mut Big) { owns *a; owns *b; ensures *a == old(*b); ensures *b == old(*a); }\n')
if __name__=='__main__': main()
