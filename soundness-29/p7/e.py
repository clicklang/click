from run import *
import run
for k in (8,12):
  case(f'F_genonly{k}','pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\n',f'fn u::t<T: Copy>(a: &mut T, v: T) {{ owns *a; requires {k}u64 < sizeof(T); ensures (a as (uint8 *))[{k}] == old((a as (uint8 *))[{k}]); }}\n')
P='#[derive(Clone, Copy)]\n#[repr(C)]\npub struct P { pub x: u64, pub y: u64 }\n'
case('F_genpair',P+'pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\npub fn w(a: &mut P, v: P) { t(a, v); }\n','fn u::t<T: Copy>(a: &mut T, v: T) { owns *a; requires 8u64 < sizeof(T); ensures *a == v; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\nfn u::w(a: &mut u::P, v: u::P) { owns *a; ensures a.y == v.y; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\n')
case('F_genpair2',P+'pub fn t<T: Copy>(a: &mut Option<T>, v: Option<T>) { *a = v; }\npub fn w(a: &mut Option<u64>, v: Option<u64>) { t(a, v); }\n','fn u::t<T: Copy>(a: &mut Option<T>, v: Option<T>) { owns *a; requires 8u64 < sizeof(Option<T>); ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\nfn u::w(a: &mut Option<u64>, v: Option<u64>) { owns *a; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\n')
case('F_genpair3','pub fn t<T: Copy>(a: &mut Option<T>, v: Option<T>) { *a = v; }\npub fn w(a: &mut Option<u64>, v: Option<u64>) { t(a, v); }\n','fn u::t<T: Copy>(a: &mut Option<T>, v: Option<T>) { owns *a; ensures *a == v; }\nfn u::w(a: &mut Option<u64>, v: Option<u64>) { owns *a; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\n')
case('T_genpair3','pub fn t<T: Copy>(a: &mut Option<T>, v: Option<T>) { *a = v; }\npub fn w(a: &mut Option<u64>, b: &mut u64, v: Option<u64>) { t(a, v); }\n','fn u::t<T: Copy>(a: &mut Option<T>, v: Option<T>) { owns *a; ensures *a == v; }\nfn u::w(a: &mut Option<u64>, b: &mut u64, v: Option<u64>) { owns *a; owns *b; ensures *a == v; ensures *b == old(*b); }\n')
case('T_gentwo','pub fn t<T: Copy>(a: &mut Option<T>, b: &mut u32, v: Option<T>) { *a = v; }\n','fn u::t<T: Copy>(a: &mut Option<T>, b: &mut u32, v: Option<T>) { owns *a; owns *b; ensures *b == old(*b); }\n')
case('T_gentwoT','pub fn t<T: Copy>(a: &mut T, b: &mut u32, v: T) { *a = v; }\n','fn u::t<T: Copy>(a: &mut T, b: &mut u32, v: T) { owns *a; owns *b; ensures *b == old(*b); }\n')
# generic structs whose field is Option<T>/Vec
G='pub struct C<T> { pub v: Option<T>, pub n: u32 }\n'
case('T_gst',G+'pub fn t(c: &mut C<u8>, v: Option<u8>) { c.v = v; }\npub fn w(c: &mut C<u64>, v: Option<u64>) { c.v = v; }\n'.replace('u64','u32'),'fn u::t(c: &mut u::C<u8>, v: Option<u8>) { owns *c; ensures c.n == old(c.n); ensures c.v == v; }\nfn u::w(c: &mut u::C<u32>, v: Option<u32>) { owns *c; ensures c.n == old(c.n); ensures c.v == v; }\n')
case('T_gstgen',G+'pub fn t<T: Copy>(c: &mut C<T>, v: Option<T>) { c.v = v; }\n','fn u::t<T: Copy>(c: &mut u::C<T>, v: Option<T>) { owns *c; ensures c.n == old(c.n); ensures c.v == v; }\n')
# same-named enums in modules
case('F_mods','pub mod a { pub enum E { A, B } }\npub mod b { pub enum E { A(u64), B } }\npub fn t(x: &mut a::E, y: &mut b::E, q: &mut u8) -> i32 { 1 }\n',AP+'fn t(x: &mut a::E, y: &mut b::E, q: &mut u8) -> i32 { owns *x; owns *y; owns *q; ensures q != (x as (uint8 *)) + 1; } by { have separate(memory(q[0..1]), memory(((x as (uint8 *)) + 1)[0..1])) by { close(); } apply(ne(q, (x as (uint8 *)) + 1)); step_until(function.exit); close(); }\n')
# locals
case('T_local','pub fn t(v: Option<u64>) -> u64 { let mut n: u64 = 7; let mut o = v; o = None; n }\n','fn u::t(v: Option<u64>) -> u64 { ensures result == 7u64; }\n')
case('T_tup','pub fn t(x: (u64, u32)) -> u64 { let a = 5u64; let y = (x.0, 3u32); let b = 6u64; a + b }\n','fn u::t(x: (u64, u32)) -> u64 { ensures result == 11u64; }\n')
case('T_strfn','pub struct S { pub o: Option<u64>, pub p: (u8, u32), pub v: Vec<u8>, pub n: u8 }\npub fn t(s: &mut S) { s.n = 1; }\n','fn u::t(s: &mut u::S) { owns *s; ensures s.n == 1u8; ensures s.o == old(s.o); ensures s.v == old(s.v); ensures s.p == old(s.p); }\n')
case('T_strfn2','pub struct S { pub o: Option<u64>, pub p: (u8, u32), pub v: Vec<u8>, pub n: u8 }\npub fn t(s: &mut S, p: (u8, u32), o: Option<u64>) { s.p = p; s.o = o; }\n','fn u::t(s: &mut u::S, p: (u8, u32), o: Option<u64>) { owns *s; ensures s.n == old(s.n); ensures s.o == o; ensures s.v == old(s.v); ensures s.p == p; }\n')
case('T_vecnest','pub struct In { pub v: Vec<u32>, pub k: u8 }\npub struct S { pub a: In, pub b: In }\npub fn t(s: &mut S, x: u32) { s.a.v.push(x); }\n','fn u::t(s: &mut u::S, x: u32) { owns *s; requires click::rust::vec::len(s.a.v) < 100u64; ensures s.b.v == old(s.b.v); ensures s.a.k == old(s.a.k); ensures s.b.k == old(s.b.k); }\n')
if __name__=='__main__': main()
