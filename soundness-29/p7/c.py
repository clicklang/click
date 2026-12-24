from run import *
import run
big='pub enum Big { A(u64,u64,u64,u64,u64,u64,u64,u64), B }\n'
st=big+'pub fn t(a: &mut Big, v: Big) { *a = v; }\n'
for k in (4,8,16,40,70):
  for nm,req in (('eq','requires sizeof(Big) == 72u64;'),('gt',f'requires {k}u64 < sizeof(Big);')):
    case(f'F_big{nm}{k}',st,f'fn t(a: &mut Big, v: Big) {{ owns *a; {req} ensures (a as (uint8 *))[{k}] == old((a as (uint8 *))[{k}]); }}\n')
    if k%8==0: case(f'F_bigw{nm}{k}',st,f'fn t(a: &mut Big, v: Big) {{ owns *a; {req.replace(str(k)+"u64 <",str(k+7)+"u64 <")} ensures (a as (uint64 *))[{k//8}] == old((a as (uint64 *))[{k//8}]); }}\n')
case('T_bigst',st,'fn t(a: &mut Big, v: Big) { owns *a; ensures *a == v; }\n')
# byte write to raw part, whole value kept?
case('T_big2',big+'pub fn t(a: &mut Big, b: &mut Big, v: Big) { *a = v; }\n','fn t(a: &mut Big, b: &mut Big, v: Big) { owns *a; owns *b; ensures *b == old(*b); }\n')
case('F_bigsize',big+'pub fn t(a: &Big) -> i32 { 1 }\n','fn t(a: &Big) -> i32 { views *a; ensures sizeof(Big) == 8u64; }\n')
case('F_bigsize72',big+'pub fn t(a: &Big) -> i32 { 1 }\n','fn t(a: &Big) -> i32 { views *a; ensures sizeof(Big) <= 64u64; }\n')
case('F_bigview',big+'pub fn t(a: &Big) -> i32 { 1 }\n','fn t(a: &Big) -> i32 { views *a; ensures viewable((a as (uint8 *))[0..8]) == true; ensures sizeof(Big) == 8u64; }\n')
# sizeof facts of sized ones
for n,ty,dec,sz in [('u8','Option<u8>','',2),('u64','Option<u64>','',16),('vec','Vec<u8>','',24),('two','Two','pub enum Two { A, B }\n',1),('res','Result<u32, u32>','',8)]:
  u='' if dec else 'u::'
  for tag,val in (('T_',sz),('F_',8 if sz!=8 else 16),('F2',sz+1)):
    case(f'{tag}so{n}',dec+f'pub fn t(a: &{ty}) -> i32 {{ 1 }}\n',f'fn {u}t(a: &{ty}) -> i32 {{ views *a; ensures sizeof({ty}) == {val}u64; }}\n')
  case(f'T_al{n}',dec+f'pub fn t(a: &{ty}) -> i32 {{ 1 }}\n',f'fn {u}t(a: &{ty}) -> i32 {{ views *a; ensures viewable((a as (uint8 *))[0..{sz}]); }}\n')
  case(f'F_al{n}',dec+f'pub fn t(a: &{ty}) -> i32 {{ 1 }}\n',f'fn {u}t(a: &{ty}) -> i32 {{ views *a; ensures viewable((a as (uint8 *))[0..{sz+1}]); }}\n')
# one-variant zero size: store
one='pub enum One { A }\n'
case('T_onestore',one+'pub fn t(a: &mut One, b: &mut u8, v: One) { *a = v; }\n','fn t(a: &mut One, b: &mut u8, v: One) { owns *a; owns *b; ensures *b == old(*b); }\n')
case('F_onestore',one+'pub fn t(a: &mut One, b: &mut u8, v: One) { *b = 3; }\n','fn t(a: &mut One, b: &mut u8, v: One) { owns *a; owns *b; ensures *b == old(*b); }\n')
case('F_onene',one+'pub fn t(a: &mut One, b: &mut u8) -> i32 { 1 }\n',AP+'fn t(a: &mut One, b: &mut u8) -> i32 { owns *a; owns *b; ensures 0u64 < sizeof(One); ensures b != (a as (uint8 *)); } by { have separate(memory(b[0..1]), memory((a as (uint8 *))[0..1])) by { close(); } apply(ne(b, (a as (uint8 *)))); step_until(function.exit); close(); }\n')
# niche/ptr aligned: alignment facts
case('F_alig','pub fn t(a: &Option<u8>) -> i32 { 1 }\n','fn u::t(a: &Option<u8>) -> i32 { views *a; ensures address(a) % 8u64 == 0u64; }\n')
case('F_alig2','pub fn t(a: &Option<u8>) -> i32 { 1 }\n','fn u::t(a: &Option<u8>) -> i32 { views *a; ensures address(a) % 2u64 == 0u64; }\n')
case('T_alig8','pub fn t(a: &Option<u64>) -> i32 { 1 }\n','fn u::t(a: &Option<u64>) -> i32 { views *a; ensures address(a) % 8u64 == 0u64; }\n')
case('F_alig16','pub fn t(a: &Option<u64>) -> i32 { 1 }\n','fn u::t(a: &Option<u64>) -> i32 { views *a; ensures address(a) % 16u64 == 0u64; }\n')
if __name__=='__main__': main()
