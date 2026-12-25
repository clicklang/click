from run import *
import run
RD='pub fn t(b: %s) -> bool { %s }\n'
case('T_optref',RD%('Option<&bool>','match b { Some(x) => *x, None => false }'),'fn u::t(b: Option<&bool>) -> bool { ensures 0 == 0; }\n')
case('T_optrefu8','pub fn t(b: Option<&u8>) -> u8 { match b { Some(x) => *x, None => 0 } }\n','fn u::t(b: Option<&u8>) -> u8 { ensures 0 == 0; }\n')
case('T_slice','pub fn t(b: &[bool]) -> bool { b[0] }\n','fn u::t(b: &[bool]) -> bool { requires b.len() > 0; ensures result == b[0]; }\n')
case('T_struct','pub struct S { pub a: u32, pub b: bool }\n'+RD%('&S','b.b'),'fn u::t(b: &u::S) -> bool { ensures result == b.b; }\n')
case('T_genst','pub struct S<T> { pub a: u32, pub b: T }\npub fn t(s: &S<bool>) -> bool { s.b }\n','fn u::t(s: &u::S<bool>) -> bool { views *s; ensures result == s.b; }\n')
case('T_tup','pub fn t(s: (bool, u32)) -> bool { s.0 }\n','fn u::t(s: (bool, u32)) -> bool { ensures result == s.0; }\n')
case('T_optm','pub fn t(b: &mut Option<bool>) -> bool { match *b { Some(x) => { *b = Some(!x); x } None => false } }\n','fn u::t(b: &mut Option<bool>) -> bool { owns *b; ensures 0 == 0; }\n')
case('T_en','pub enum E { A(bool), B }\npub fn t(e: &E) -> bool { match *e { E::A(x) => x, E::B => false } }\n','fn u::t(e: &u::E) -> bool { views *e; ensures 0 == 0; }\n')
case('T_field','pub struct H<\'a> { pub b: &\'a bool }\npub fn t(h: H) -> bool { *h.b }\n','fn u::t(h: u::H) -> bool { views *h.b; ensures result == *h.b; }\n')
case('T_rr','pub fn t(b: &&bool) -> bool { **b }\n','fn u::t(b: &&bool) -> bool { views *b; views **b; ensures 0 == 0; }\n')
# extern callees
X='extern "C" { fn g(b: &mut bool); }\npub fn t(b: &mut bool) -> bool { unsafe { g(b) }; *b }\n'
X2='#[inline(never)] pub fn g(b: &mut bool) { *b = true; }\npub fn t(b: &mut bool) -> bool { g(b); *b }\n'
T='fn u::t(b: &mut bool) -> bool { owns *b; ensures 0 == 0; }\n'
for n,rs in (('x',X),('i',X2)):
  case('T_ext_'+n,rs,'extern fn u::g(b: &mut bool) { owns *b; }\n'+T)
  case('F_extb_'+n,rs,'extern fn u::g(b: &mut bool) { owns (b as (uint8 *))[0..1]; }\n'+T)
  case('F_extu_'+n,rs,'extern fn u::g(b: &mut bool) { owns uninitialized(*b); }\n'+T)
  case('F_extr_'+n,rs,'extern fn u::g(b: &mut bool) { owns b[0..1]; }\n'+T)
  case('F_extt_'+n,rs,'extern fn u::g(b: &mut bool) { owns *b; }\n'+T.replace('0 == 0','result'))
U='pub fn t(b: &mut bool) -> bool { let p = b as *mut bool as *mut u8; unsafe { *p = 2; } *b }\n'
case('F_unsafe',U,T); case('F_transm','pub fn t(x: u8) -> bool { unsafe { std::mem::transmute::<u8, bool>(x) } }\n','fn u::t(x: u8) -> bool { ensures 0 == 0; }\n')
case('F_range2','pub fn t(b: &bool) -> bool { *b }\n','fn u::t(b: &bool) -> bool { views b[0..2]; ensures 0 == 0; }\n')
if __name__=='__main__': main()
