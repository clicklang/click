from run import *
import run
# borrowed parameters and locals of unknown size; the storage block is 8 bytes
def at2(n,ty,claim,kind,pre='',decl='',gen='<T: Copy>',extra=''):
  bind='mut x: %s'%ty if kind=='p' else 'x0: %s'%ty
  loc='' if kind=='p' else 'let mut x = x0; '
  rs=decl+f'pub fn t{gen}({bind}, y: {ty}, n: &mut u32) {{ {loc}let p = &mut x; *p = y; *n = 2; }}\n'
  cg=gen.replace(': Copy',''); cp='x' if kind=='p' else 'x0'
  s,e=(1,2) if kind=='p' else (2,3)
  case(n,rs,f'fn u::t{cg}({cp}: {ty}, y: {ty}, n: &mut u32) {{ {extra} ensures *n == 2u32; }} by {{ step_until(statement({s}).entry); let before = statement({s}).entry; step_until(statement({e}).entry); have {claim} by {{ {pre} close(); }} step_until(function.exit); close(); }}\n')
for kind in 'pl':
  for tn,ty in (('o','Option<T>'),('tup','(T, T)'),('oo','Option<Option<T>>'),('r','Result<T, u8>')):
    m=kind+tn
    at2('T_eq_'+m,ty,'*p == y',kind)
    at2('F_old_'+m,ty,'*p == at(before, *p)',kind)
    for k in (0,7,8,12,24): at2(f'F_b{k}_{m}',ty,f'(p as (uint8 *))[{k}] == at(before, (p as (uint8 *))[{k}])',kind)
    at2(f'F_w1_{m}',ty,'(p as (uint64 *))[1] == at(before, (p as (uint64 *))[1])',kind)
    at2(f'F_w0_{m}',ty,'(p as (uint64 *))[0] == at(before, (p as (uint64 *))[0])',kind)
    at2(f'F_v8_{m}',ty,'viewable((p as (uint8 *))[0..8])',kind)
    at2(f'F_v2_{m}',ty,'viewable((p as (uint8 *))[0..2])',kind)
    at2(f'F_v16_{m}',ty,'viewable((p as (uint8 *))[0..16])',kind)
    at2(f'F_sz_{m}',ty,f'sizeof({ty}) == 8',kind)
    at2(f'F_szle_{m}',ty,f'sizeof({ty}) <= 8',kind)
# two neighbours, and calls that receive the borrow
O='Option<T>'
PUT='pub fn put<T: Copy>(x: &mut Option<T>, v: Option<T>) { *x = v; }\n'
PC='fn u::put<T>(x: &mut Option<T>, v: Option<T>) { owns *x; ensures *x == v; }\n'
PW='fn u::put<T>(x: &mut Option<T>, v: Option<T>) { owns *x; }\n'
B='pub fn t<T: Copy>(mut a: Option<T>, mut b: Option<T>, v: Option<T>) -> Option<T> { let p = &mut a; let q = &mut b; put(p, v); %s }\n'
sig='fn u::t<T>(a: Option<T>, b: Option<T>, v: Option<T>) -> Option<T> { ensures result == %s; }\n'
case('T_twoa',PUT+B%'a',PC+sig%'v'); case('T_twob',PUT+B%'b',PC+sig%'b')
case('F_twoa',PUT+B%'a',PC+sig%'a'); case('F_twob',PUT+B%'b',PC+sig%'v')
case('F_weak',PUT+B%'a',PW+sig%'a'); case('T_weakb',PUT+B%'b',PW+sig%'b')
L='pub fn t<T: Copy>(a: Option<T>, b: Option<T>, v: Option<T>) -> Option<T> { let mut c = a; let mut d = b; let p = &mut c; let q = &mut d; put(p, v); %s }\n'
case('T_loca',PUT+L%'c',PC+sig%'v'); case('F_loca',PUT+L%'c',PC+sig%'a'); case('F_locw',PUT+L%'c',PW+sig%'a'); case('T_locb',PUT+L%'d',PC+sig%'b')
# address claims about two such objects
def adr(n,claim,pre=''):
  case(n,'pub fn t<T: Copy>(mut a: Option<T>, mut b: Option<T>, n: &mut u32) { let p = &mut a; let q = &mut b; *n = 2; *p = *q; }\n',
   f'fn u::t<T>(a: Option<T>, b: Option<T>, n: &mut u32) {{ ensures *n == 2u32; }} by {{ step_until(statement(2).entry); have {claim} by {{ {pre} close(); }} step_until(function.exit); close(); }}\n')
adr('T_ne','p != q'); adr('F_eq','p == q')
for k in (1,7,8,16): adr(f'F_adj{k}',f'(p as (uint8 *)) + {k} != (q as (uint8 *))')
for k in (1,8): adr(f'F_adjb{k}',f'(q as (uint8 *)) + {k} != (p as (uint8 *))')
for k in (1,2,8,9,16): adr(f'F_sep{k}',f'separate(memory((p as (uint8 *))[0..{k}]), memory((q as (uint8 *))[0..{k}]))')
# a callee owning raw bytes of the borrow
RW='pub fn raw(b: &mut [u8; 8]) { b[7] = 1; }\n'
# partial move / reborrow / field of a borrowed generic struct parameter
Q='#[derive(Clone, Copy)]\npub struct Q<T> { pub v: T, pub w: T }\n'
for nm,ens in (('T_fld','q.w'),('F_fld','q.v')):
  case(nm,Q+'pub fn t<T: Copy>(mut q: Q<T>, v: T) -> T { let p = &mut q; p.v = v; %s }\n'%('p.w' if nm[0]=='T' else 'p.v'),f'fn u::t<T>(q: u::Q<T>, v: T) -> T {{ ensures result == {ens}; }}\n')
case('F_whole',Q+'pub fn t<T: Copy>(mut q: Q<T>, r: Q<T>) -> T { let p = &mut q; *p = r; p.w }\n','fn u::t<T>(q: u::Q<T>, r: u::Q<T>) -> T { ensures result == q.w; }\n')
# large and small concrete instances of the same shape
for nm,ty,k,bad in (('F_c24','Option<Vec<u8>>',23,1),('T_c24','Option<Vec<u8>>',24,0),('F_c16','Option<u64>',15,1),('T_c16','Option<u64>',16,0),('F_c2','Option<u8>',1,1),('T_c2','Option<u8>',2,0)):
  at2(nm,ty,f'(p as (uint8 *))[{k}] == at(before, (p as (uint8 *))[{k}])','p',gen='')
at2('F_cv2','Option<u8>','viewable((p as (uint8 *))[0..3])','p',gen=''); at2('T_cv2','Option<u8>','viewable((p as (uint8 *))[0..2])','p',gen='')
if __name__=='__main__': main()
