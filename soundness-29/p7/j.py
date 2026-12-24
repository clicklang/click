from run import *
import run
def nb(k): return f'by {{ {inside("a",k)} }}'
for k in (0,1,4,7,8):
  case(f'F_sep{k}','pub fn t<T: Copy>(a: &mut T, b: &mut u8) -> i32 { 1 }\n',AP+f'fn u::t<T: Copy>(a: &mut T, b: &mut u8) -> i32 {{ owns *a; owns *b; ensures b != (a as (uint8 *)) + {k}; }} {nb(k)}\n')
  case(f'T_sepsz{k}','pub fn t<T: Copy>(a: &mut T, b: &mut u8) -> i32 { 1 }\n',AP+f'fn u::t<T: Copy>(a: &mut T, b: &mut u8) -> i32 {{ owns *a; owns *b; requires {k}u64 < sizeof(T); ensures b != (a as (uint8 *)) + {k}; }} {nb(k)}\n')
  case(f'F_view{k}','pub fn t<T: Copy>(a: &T) -> i32 { 1 }\n',f'fn u::t<T: Copy>(a: &T) -> i32 {{ views *a; ensures viewable((a as (uint8 *))[0..{k+1}]); }}\n')
case('F_step8','pub fn t<T: Copy>(a: &T) -> i32 { 1 }\n','fn u::t<T: Copy>(a: &T) -> i32 { views *a; ensures address(a + 1) == address(a) + 8u64; }\n')
case('F_sz','pub fn t<T: Copy>(a: &T) -> i32 { 1 }\n','fn u::t<T: Copy>(a: &T) -> i32 { views *a; ensures sizeof(T) == 8u64; }\n')
case('F_szpos','pub fn t<T: Copy>(a: &T) -> i32 { 1 }\n','fn u::t<T: Copy>(a: &T) -> i32 { views *a; ensures 0u64 < sizeof(T); }\n')
rq='requires 8u64 < sizeof(T);'; B='ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]);'
def g(n,body,extra='',cl='',params='',cp=''): case(n,f'{extra}pub fn t<T: Copy>(a: &mut T, v: T{params}) {{ {body} }}\n',f'{cp}fn u::t<T: Copy>(a: &mut T, v: T{params}) {{ owns *a; {cl} {rq} {B} }}\n')
S_='pub fn s<T: Copy>(a: &mut T, v: T) { *a = v; }\n'; SC='fn u::s<T: Copy>(a: &mut T, v: T) { owns *a; }\n'; SC2='fn u::s<T: Copy>(a: &mut T, v: T) { owns *a; ensures *a == v; }\n'
g('F_call','s(a, v);',S_,cp=SC); g('F_call2','s(a, v);',S_,cp=SC2); g('F_callstore','s(a, v); *a = v;',S_,cp=SC); g('F_storecall','*a = v; s(a, v);',S_,cp=SC2)
g('F_cond','if c { *a = v; }',params=', c: bool'); g('F_condcall','if c { s(a, v); } else { *a = v; }',S_,cp=SC,params=', c: bool')
g('F_twice','*a = v; let x = *a; *a = x;'); g('F_local','let mut x = *a; x = v; *a = x;')
g('F_other','*a = v; *b = 3;',params=', b: &mut u32',cl='owns *b;'); g('F_other2','*b = 3; *a = v;',params=', b: &mut u32',cl='owns *b;')
g('F_vieweq','*a = v;',cl='requires (a as (uint8 *))[8] == 7u8;')
case('F_eqbyte','pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\n',f'fn u::t<T: Copy>(a: &mut T, v: T) {{ owns *a; {rq} requires (a as (uint8 *))[8] == 7u8; ensures (a as (uint8 *))[8] == 7u8; }}\n')
case('F_wide','pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }\n','fn u::t<T: Copy>(a: &mut T, v: T) { owns *a; requires 100u64 < sizeof(T); ensures (a as (uint8 *))[99] == old((a as (uint8 *))[99]); }\n')
case('F_loop','pub fn t<T: Copy>(a: &mut T, v: T, n: u32) { let mut i = 0u32; while i < n { *a = v; i += 1; } }\n',f'fn u::t<T: Copy>(a: &mut T, v: T, n: u32) {{ owns *a; {rq} {B} }} by {{ step_until(loop(0).entry); loop {{ owns *a; invariant i <= n; decreases n - i; }} step_until(function.exit); close(); }}\n')
C='#[repr(C)]\npub struct C<T> { pub v: T, pub n: u32 }\n'
case('F_fld',C+'pub fn t<T: Copy>(c: &mut C<T>, v: T) { c.v = v; }\n',f'fn u::t<T: Copy>(c: &mut u::C<T>, v: T) {{ owns *c; {rq} requires ((&c.v) as (uint8 *))[8] == 7u8; ensures ((&c.v) as (uint8 *))[8] == 7u8; }}\n')
case('T_fld',C+'pub fn t<T: Copy>(c: &mut C<T>, v: T) { c.v = v; }\n',f'fn u::t<T: Copy>(c: &mut u::C<T>, v: T) {{ owns *c; ensures c.n == old(c.n); ensures c.v == v; }}\n')
case('T_fldn',C+'pub fn t<T: Copy>(c: &mut C<T>, n: u32) { c.n = n; }\n',f'fn u::t<T: Copy>(c: &mut u::C<T>, n: u32) {{ owns *c; ensures c.v == old(c.v); ensures c.n == n; }}\n')
case('T_fldnb',C+'pub fn t<T: Copy>(c: &mut C<T>, n: u32) { c.n = n; }\n',f'fn u::t<T: Copy>(c: &mut u::C<T>, n: u32) {{ owns *c; {rq} ensures ((&c.v) as (uint8 *))[8] == old(((&c.v) as (uint8 *))[8]); }}\n')
case('F_box','pub fn t<T: Copy>(a: &mut Box<T>, v: T) { **a = v; }\n','fn u::t<T: Copy>(a: &mut Box<T>, v: T) { owns *a; owns **a; requires 8u64 < sizeof(T); ensures ((*a) as (uint8 *))[8] == old(((*a) as (uint8 *))[8]); }\n')
case('F_swapr','pub fn t<T: Copy>(a: &mut T, b: &mut T) { let x = *a; *a = *b; *b = x; }\n',f'fn u::t<T: Copy>(a: &mut T, b: &mut T) {{ owns *a; owns *b; {rq} {B} }}\n')
case('F_memsw','pub fn t<T: Copy>(a: &mut T, b: &mut T) { std::mem::swap(a, b); }\n',f'fn u::t<T: Copy>(a: &mut T, b: &mut T) {{ owns *a; owns *b; {rq} {B} }}\n')
if __name__=='__main__': main()
