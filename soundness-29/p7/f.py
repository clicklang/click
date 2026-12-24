from run import *
import run
P='#[derive(Clone, Copy)]\n#[repr(C)]\npub struct P { pub x: u64, pub y: u8 }\n'
R=P+'pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\npub fn w(a: &mut P, v: P) -> u8 { t(a, v); a.y }\n'
G='fn u::t<T: Copy>(a: &mut T, v: T) { owns *a; requires 8u64 < sizeof(T); ensures *a == v; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }\n'
G2=G.replace('ensures *a == v; ','')
for n,g in (('',G),('n',G2)):
  case('F_w1'+n,R,g+'fn u::w(a: &mut u::P, v: u::P) -> u8 { owns *a; ensures result == old(a.y); }\n')
  case('F_w2'+n,R,g+'fn u::w(a: &mut u::P, v: u::P) -> u8 { owns *a; requires a.y == 1u8; requires v.y == 0u8; ensures result == 1u8; }\n')
  case('F_w3'+n,R,g+'fn u::w(a: &mut u::P, v: u::P) -> u8 { owns *a; requires a.y == 1u8; requires v.y == 0u8; ensures 0 == 1; }\n')
R2=P+'pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\npub fn w() -> u8 { let mut a = P { x: 0, y: 1 }; t(&mut a, P { x: 0, y: 0 }); a.y }\n'
case('F_w4',R2,G+'fn u::w() -> u8 { ensures result == 1u8; }\n')
case('F_w5',R2,G2+'fn u::w() -> u8 { ensures result == 1u8; }\n')
case('T_w4',R2,'fn u::t<T: Copy>(a: &mut T, v: T) { owns *a; ensures *a == v; }\n fn u::w() -> u8 { ensures result == 0u8; }\n')
if __name__=='__main__': main()
