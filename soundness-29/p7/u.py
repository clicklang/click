from run import *
import run
def adr(n,ty,claim,gen='<T: Copy>'):
  case(n,f'pub fn t{gen}(mut a: {ty}, mut b: {ty}, n: &mut u32) {{ let p = &mut a; let q = &mut b; *n = 2; *p = *q; }}\n',
   f'fn u::t{gen.replace(": Copy","")}(a: {ty}, b: {ty}, n: &mut u32) {{ ensures *n == 2u32; }} by {{ step_until(statement(2).entry); have {claim} by {{ close(); }} step_until(function.exit); close(); }}\n')
for tn,ty,gen in (('u32','u32',''),('u8','u8',''),('ou8','Option<u8>',''),('ou64','Option<u64>',''),('ot','Option<T>','<T: Copy>')):
  for k in (1,2,4,8,16): adr(f'A_{tn}_adj{k}',ty,f'(p as (uint8 *)) + {k} != (q as (uint8 *))',gen)
  for k in (1,2,3,4,8,16,17): adr(f'A_{tn}_sep{k}',ty,f'separate(memory((p as (uint8 *))[0..{k}]), memory((q as (uint8 *))[0..{k}]))',gen)
  for k in (1,2,3,4,8,9,16,17): adr(f'A_{tn}_view{k}',ty,f'viewable((p as (uint8 *))[0..{k}])',gen)
if __name__=='__main__': main()
