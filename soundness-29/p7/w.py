from run import *
import run
def c2(n,callee,cc,body,cl,pre=''):
  case(n,callee+'\n'+body+'\n',cc+'\n'+cl+'\n')
# a callee whose contract takes eight raw bytes of the borrow
G='pub fn g<T: Copy>(x: &mut Option<T>) {}'
for k in (2,8,9,16):
  for m in ('views','owns'):
    for loc in 'pl':
      b='pub fn t<T: Copy>(mut a: Option<T>) { let p = &mut a; g(p); }' if loc=='p' else 'pub fn t<T: Copy>(a: Option<T>) { let mut b = a; let p = &mut b; g(p); }'
      c2(f'F_raw_{m}{k}{loc}',G,f'fn u::g<T>(x: &mut Option<T>) {{ {m} (x as (uint8 *))[0..{k}]; }}',b,'fn u::t<T>(a: Option<T>) { ensures 0 == 0; }')
# the same bytes claimed through a caller holding only *x
for k in (1,2,8): c2(f'F_own_{k}',G,f'fn u::g<T>(x: &mut Option<T>) {{ views (x as (uint8 *))[0..{k}]; }}','pub fn t<T: Copy>(a: &mut Option<T>) { g(a); }','fn u::t<T>(a: &mut Option<T>) { owns *a; ensures 0 == 0; }')
# whole object in, whole object out
H='pub fn h<T: Copy>(x: &mut Option<T>) {}'
c2('T_who',H,'fn u::h<T>(x: &mut Option<T>) { owns *x; }','pub fn t<T: Copy>(mut a: Option<T>) { let p = &mut a; h(p); }','fn u::t<T>(a: Option<T>) { ensures 0 == 0; }')
c2('F_big',H,'fn u::h<T>(x: &mut Option<T>) { owns *x; ensures (x as (uint8 *))[8] == old((x as (uint8 *))[8]); }','pub fn t<T: Copy>(mut a: Option<T>) { let p = &mut a; h(p); }','fn u::t<T>(a: Option<T>) { ensures 0 == 0; }')
c2('T_bigsz',H,'fn u::h<T>(x: &mut Option<T>) { owns *x; requires sizeof(Option<T>) <= 8; }','pub fn t<T: Copy>(mut a: Option<T>) { let p = &mut a; h(p); }','fn u::t<T>(a: Option<T>) { requires sizeof(Option<T>) <= 8; ensures 0 == 0; }')
c2('F_szreq',H,'fn u::h<T>(x: &mut Option<T>) { owns *x; requires sizeof(Option<T>) <= 8; }','pub fn t<T: Copy>(mut a: Option<T>) { let p = &mut a; h(p); }','fn u::t<T>(a: Option<T>) { ensures 0 == 0; }')
c2('F_szreq2',H,'fn u::h<T>(x: &mut Option<T>) { owns *x; requires sizeof(Option<T>) >= 8; }','pub fn t<T: Copy>(mut a: Option<T>) { let p = &mut a; h(p); }','fn u::t<T>(a: Option<T>) { ensures 0 == 0; }')
# contradiction: a two-byte option with eight viewable bytes
W='pub fn t<T: Copy>(mut a: Option<T>, y: Option<T>) { let p = &mut a; *p = y; }'
for nm,rq,cl in (('F_small','sizeof(Option<T>) == 2','viewable((p as (uint8 *))[0..8])'),('F_small3','sizeof(Option<T>) == 2','viewable((p as (uint8 *))[2..3])'),('F_smallsum','sizeof(Option<T>) == 2','0 == 1')):
  c2(nm,W,'',"",f'fn u::t<T>(a: Option<T>, y: Option<T>) {{ requires {rq}; ensures 0 == 0; }} by {{ step_until(statement(1).entry); have {cl} by {{ close(); }} step_until(function.exit); close(); }}')
if __name__=='__main__': main()
