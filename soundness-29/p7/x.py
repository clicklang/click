from run import *
import run
case('T_ref','pub fn t(b: &bool) -> bool { *b }\n','fn u::t(b: &bool) -> bool { views *b; ensures result == *b; }\n')
case('T_nov','pub fn t(b: &bool) -> bool { *b }\n','fn u::t(b: &bool) -> bool { ensures result == *b; }\n')
S2='#[repr(C)]\npub struct S { pub a: u32, pub b: bool, pub c: bool }\n'
case('T_fld',S2+'pub fn t(s: &S) -> bool { s.b }\n','fn u::t(s: &u::S) -> bool { views *s; ensures result == s.b; }\n')
case('T_fldn',S2+'pub fn t(s: &S) -> bool { s.b }\n','fn u::t(s: &u::S) -> bool { ensures result == s.b; }\n')
case('T_set',S2+'pub fn t(s: &mut S, v: bool) -> bool { s.b = v; s.b }\n','fn u::t(s: &mut u::S, v: bool) -> bool { owns *s; ensures result == v; ensures s.c == old(s.c); }\n')
case('T_one',S2+'pub fn t(s: &mut S) -> bool { s.b }\n','fn u::t(s: &mut u::S) -> bool { owns s.b; ensures result == s.b; }\n')
case('T_call',S2+'pub fn g(s: &S) -> bool { s.b }\npub fn t(s: &mut S) -> bool { s.b = true; g(s) }\n','fn u::g(s: &u::S) -> bool { views *s; ensures result == s.b; }\nfn u::t(s: &mut u::S) -> bool { owns *s; ensures result; }\n')
case('T_byv',S2+'pub fn t(s: S) -> bool { if s.b { s.c } else { false } }\n','fn u::t(s: u::S) -> bool { ensures result == (s.b and s.c); }\n')

E='ensures 0 == 0;'
case('T_opt','pub fn t(b: Option<bool>) -> bool { match b { Some(x) => x, None => false } }\n','fn u::t(b: Option<bool>) -> bool { '+E+' }\n')
case('T_optr','pub fn t(b: &Option<bool>) -> bool { match *b { Some(x) => x, None => false } }\n','fn u::t(b: &Option<bool>) -> bool { views *b; '+E+' }\n')
case('T_box','pub fn t(a: Box<bool>) -> bool { *a }\n','fn u::t(a: Box<bool>) -> bool { '+E+' }\n')
case('T_boxu','pub fn t(a: Box<u8>) -> u8 { *a }\n','fn u::t(a: Box<u8>) -> u8 { '+E+' }\n')
case('T_mut','pub fn t(b: &mut bool) -> bool { let r = *b; *b = !r; r }\n','fn u::t(b: &mut bool) -> bool { owns *b; ensures result == old(*b); }\n')
case('T_mutd','pub fn t(b: &mut bool) -> bool { let r = *b; *b = !r; r }\n','fn u::t(b: &mut bool) -> bool { ensures result == old(*b); }\n')
case('T_wr','pub fn t(b: &mut bool, v: bool) { *b = v; }\n','fn u::t(b: &mut bool, v: bool) { owns *b; ensures *b == v; }\n')
case('T_wrrd','pub fn t(b: &mut bool, v: bool) -> bool { *b = v; *b }\n','fn u::t(b: &mut bool, v: bool) -> bool { owns *b; ensures result == v; }\n')
case('T_two','pub fn g(b: &bool) -> bool { *b }\npub fn t(v: bool) -> bool { let x = v; g(&x) }\n','fn u::g(b: &bool) -> bool { views *b; ensures result == *b; }\nfn u::t(v: bool) -> bool { ensures result == v; }\n')
case('T_pass','pub fn g(b: &bool) -> bool { *b }\npub fn t(b: &bool) -> bool { g(b) }\n','fn u::g(b: &bool) -> bool { views *b; ensures result == *b; }\nfn u::t(b: &bool) -> bool { views *b; ensures result == *b; }\n')
case('T_if','pub fn t(b: &bool) -> u32 { if *b { 1 } else { 0 } }\n','fn u::t(b: &bool) -> u32 { views *b; ensures result <= 1; }\n')
case('T_loc','pub fn t(v: bool) -> bool { let mut x = v; let p = &mut x; *p = !v; x }\n','fn u::t(v: bool) -> bool { ensures result == !v; }\n')
case('T_gen','pub fn g<T: Copy>(b: &T) -> T { *b }\npub fn t(b: &bool) -> bool { g(b) }\n','fn u::g<T>(b: &T) -> T { views *b; ensures result == *b; }\nfn u::t(b: &bool) -> bool { views *b; ensures result == *b; }\n')
case('T_ptr','pub fn t(b: &bool) -> bool { let p = b; *p }\n','fn u::t(b: &bool) -> bool { views *b; ensures result == *b; }\n')
case('T_byte','pub fn t(b: &bool) -> bool { *b }\n','fn u::t(b: &bool) -> bool { views *b; requires (b as (uint8 *))[0] <= 1u8; ensures result == *b; }\n')
case('F_v','pub fn t(b: &bool) -> bool { *b }\n','fn u::t(b: &bool) -> bool { views *b; ensures result; }\n')

P=' by { step_until(loop(0).entry); loop { %s } step_until(function.exit); close(); }\n'
RD='pub fn t(b: &bool, n: u32) -> u32 { let mut i: u32 = 0; while i < n { if *b { return i; } i += 1; } i }\n'
case('T_lr',RD,'fn u::t(b: &bool, n: u32) -> u32 { ensures result <= n; }'+P%'decreases n - i; invariant i <= n;')
case('T_lrv',RD,'fn u::t(b: &bool, n: u32) -> u32 { ensures result <= n; }'+P%'decreases n - i; views *b; invariant i <= n;')
RF='pub fn t(b: &mut bool, n: u32) -> u32 { let mut i: u32 = 0; while i < n { let v = *b; *b = !v; i += 1; } i }\n'
case('T_lf',RF,'fn u::t(b: &mut bool, n: u32) -> u32 { ensures result == n; }'+P%'decreases n - i; invariant i <= n;')
case('T_lfo',RF,'fn u::t(b: &mut bool, n: u32) -> u32 { ensures result == n; }'+P%'decreases n - i; owns *b; invariant i <= n;')
RL='pub fn t(v: bool, n: u32) -> bool { let mut b = v; let mut i: u32 = 0; while i < n { b = !b; i += 1; } b }\n'
case('T_ll',RL,'fn u::t(v: bool, n: u32) -> bool { ensures 0 == 0; }'+P%'decreases n - i; invariant i <= n;')
FL='pub fn g(b: &mut bool) { let v = *b; *b = !v; }\n'
FC='fn u::g(b: &mut bool) { ensures *b != old(*b); }\n'
case('T_cr',FL+'pub fn t(b: &mut bool) -> bool { g(b); *b }\n',FC+'fn u::t(b: &mut bool) -> bool { ensures result != old(*b); }\n')
case('T_cw',FL+'pub fn t(b: &mut bool) -> bool { g(b); g(b); *b }\n',FC.replace('ensures *b != old(*b);','ensures 0 == 0;')+'fn u::t(b: &mut bool) -> bool { ensures 0 == 0; }\n')
case('T_cl',FL+'pub fn t(v: bool) -> bool { let mut x = v; g(&mut x); x }\n',FC+'fn u::t(v: bool) -> bool { ensures result != v; }\n')
case('T_ret','pub fn g(b: &bool) -> &bool { b }\npub fn t(b: &bool) -> bool { *g(b) }\n','fn u::g(b: &bool) -> &bool { ensures result == b; }\nfn u::t(b: &bool) -> bool { ensures result == *b; }\n')
case('T_swap','pub fn t(a: &mut bool, b: &mut bool) { let x = *a; *a = *b; *b = x; }\n','fn u::t(a: &mut bool, b: &mut bool) { ensures *a == old(*b); ensures *b == old(*a); }\n')
case('T_cswap','pub fn t(a: &mut bool, b: &mut bool) { std::mem::swap(a, b); }\n','fn u::t(a: &mut bool, b: &mut bool) { ensures *a == old(*b); }\n')
case('T_rng','pub fn t(b: &bool) -> bool { *b }\n','fn u::t(b: &bool) -> bool { views b[0..1]; ensures result == *b; }\n')
case('F_false','pub fn t(b: &bool) { }\n','fn u::t(b: &bool) { ensures *b == false; }\n')
case('F_unch',FL+'pub fn t(b: &mut bool) -> bool { g(b); *b }\n',FC+'fn u::t(b: &mut bool) -> bool { ensures result == old(*b); }\n')
case('F_byte','pub fn t(b: &mut bool) { }\n','fn u::t(b: &mut bool) { ensures (b as (uint8 *))[0] == 0u8; }\n')
if __name__=='__main__': main()
