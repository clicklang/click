from run import *
import run
big='#[derive(Clone, Copy)]\npub enum Big { A(u64,u64,u64,u64,u64,u64,u64,u64), B }\n'
Rq='requires sizeof(Big) == 72u64;'
B40='ensures (a as (uint8 *))[40] == old((a as (uint8 *))[40]);'
case('F_callframe',big+'pub fn s(a: &mut Big, v: Big) { *a = v; }\npub fn t(a: &mut Big, v: Big) { s(a, v); }\n',f'fn s(a: &mut Big, v: Big) {{ owns *a; }}\nfn t(a: &mut Big, v: Big) {{ owns *a; {Rq} {B40} }}\n')
case('F_loop',big+'pub fn t(a: &mut Big, v: Big, n: u32) { let mut i = 0u32; while i < n { *a = v; i += 1; } }\n',f'fn t(a: &mut Big, v: Big, n: u32) {{ owns *a; {Rq} {B40} }} by {{ step_until(loop(0).entry); loop {{ invariant i <= n; decreases n - i; }} step_until(function.exit); close(); }}\n')
case('F_loop2',big+'pub fn t(a: &mut Big, v: Big, n: u32) { let mut i = 0u32; while i < n { *a = v; i += 1; } }\n',f'fn t(a: &mut Big, v: Big, n: u32) {{ owns *a; {Rq} {B40} }} by {{ step_until(loop(0).entry); loop {{ owns *a; invariant i <= n; decreases n - i; }} step_until(function.exit); close(); }}\n')
case('F_two',big+'pub fn t(a: &mut Big, v: Big, w: Big) { *a = v; *a = w; }\n',f'fn t(a: &mut Big, v: Big, w: Big) {{ owns *a; {Rq} {B40} }}\n')
case('F_cond',big+'pub fn t(a: &mut Big, v: Big, c: bool) { if c { *a = v; } }\n',f'fn t(a: &mut Big, v: Big, c: bool) {{ owns *a; {Rq} {B40} }}\n')
case('F_neg1',big+'pub fn t(a: &mut Big, v: Big) { *a = v; }\n',f'fn t(a: &mut Big, v: Big) {{ owns *a; {Rq} ensures (a as (uint8 *))[0] == old((a as (uint8 *))[0]); }}\n')
case('F_len',big+'pub fn t(a: &mut Big, v: Big) { *a = v; }\n',f'fn t(a: &mut Big, v: Big) {{ owns *a; {Rq} requires (a as (uint8 *))[40] == 1u8; ensures (a as (uint8 *))[40] == 1u8; }}\n')
case('F_forall',big+'pub fn t(a: &mut Big, v: Big) { *a = v; }\n',f'fn t(a: &mut Big, v: Big) {{ owns *a; {Rq} ensures forall k: uint64. 8u64 <= k and k < 72u64 ==> (a as (uint8 *))[k] == old((a as (uint8 *))[k]); }}\n')
# generic loop, generic box, generic struct field followed by field
case('F_gstruct','#[repr(C)]\npub struct C<T> { pub v: T, pub n: u32 }\npub fn t<T: Copy>(c: &mut C<T>, v: T) { c.v = v; }\n','fn u::t<T: Copy>(c: &mut u::C<T>, v: T) { owns *c; requires 8u64 < sizeof(T); requires 8u64 < sizeof(u::C<T>); ensures (c as (uint8 *))[8] == old((c as (uint8 *))[8]); }\n')
case('F_gstruct2','#[repr(C)]\npub struct C<T> { pub v: T, pub n: u32 }\npub fn t<T: Copy>(c: &mut C<T>, v: T) { c.v = v; }\n','fn u::t<T: Copy>(c: &mut u::C<T>, v: T) { owns *c; requires 8u64 < sizeof(T); ensures ((&c.v) as (uint8 *))[8] == old(((&c.v) as (uint8 *))[8]); }\n')
case('T_gstruct','pub struct C<T> { pub v: T, pub n: u32 }\npub fn t<T: Copy>(c: &mut C<T>, v: T) { c.v = v; }\n','fn u::t<T: Copy>(c: &mut u::C<T>, v: T) { owns *c; ensures c.v == v; ensures c.n == old(c.n); }\n')
case('F_swap','pub fn t<T: Copy>(a: &mut T, b: &mut T) { let x = *a; *a = *b; *b = x; }\n','fn u::t<T: Copy>(a: &mut T, b: &mut T) { owns *a; owns *b; requires 8u64 < sizeof(T); ensures *a == old(*b); ensures (b as (uint8 *))[8] == old((b as (uint8 *))[8]); }\n')
case('T_swap','pub fn t<T: Copy>(a: &mut T, b: &mut T) { let x = *a; *a = *b; *b = x; }\n','fn u::t<T: Copy>(a: &mut T, b: &mut T) { owns *a; owns *b; ensures *a == old(*b); ensures *b == old(*a); }\n')
# recorded values wide
case('F_vecpush','pub fn t(a: &mut Vec<u32>, x: u32) { a.push(x); }\n','fn u::t(a: &mut Vec<u32>, x: u32) { owns *a; requires click::rust::vec::len(*a) < 9u64; ensures (a as (uint8 *))[16] == old((a as (uint8 *))[16]); }\n')
case('F_take','pub fn t(a: &mut Option<u32>) -> Option<u32> { a.take() }\n','fn u::t(a: &mut Option<u32>) -> Option<u32> { owns *a; ensures (a as (uint8 *))[4] == old((a as (uint8 *))[4]); }\n')
# byte equality implies value equality? after same value
case('F_bytes','pub fn t(a: &mut Option<u64>) { *a = None; }\n','fn u::t(a: &mut Option<u64>) { owns *a; requires *a == Option::None; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\n')
if __name__=='__main__': main()
