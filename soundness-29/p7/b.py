from run import *
import run
for n,ty,size,decl in [('one','One',0,'pub enum One { A }\n'),('two','Two',1,'pub enum Two { A, B }\n'),
 ('big','Big',72,'pub enum Big { A(u64,u64,u64,u64,u64,u64,u64,u64), B }\n'),('b64','Big',64,'pub enum Big { A(u64,u64,u64,u64,u64,u64,u64), B }\n'),
 ('r64','R',8,'#[repr(u64)]\npub enum R { A, B }\n'),('r16','R',2,'#[repr(u16)]\npub enum R { A, B }\n'),('al','R',32,'#[repr(align(32))]\npub enum R { A, B }\n'),
 ('mixed','M',12,'pub enum M { A(u8, u32), B(u16), C(u32,u32) }\n'),('neg','N',2,'#[repr(i16)]\npub enum N { A = -5, B = 300 }\n'),
 ('data1','D',8,'pub enum D { A(u64) }\n'),('optn','Option<Two>',1,'pub enum Two { A, B }\n'),('stru','V',12,'pub enum V { A { x: u32, y: u8 }, B(u32) }\n')]:
    near(n,ty,size,decl)
EQ='fn t(a: %s, b: %s) -> i32 { owns *a; owns *b; ensures address(a) != address(b); }\n'
case('F_oneeq','pub enum One { A }\npub fn t(a: &mut One, b: &mut One) -> i32 { 1 }\n',EQ%('&mut One','&mut One'))
case('F_oneeq2','pub enum One { A }\npub fn t(a: &mut One, b: &mut u8) -> i32 { 1 }\n',EQ%('&mut One','&mut u8'))
case('T_twoeq','pub enum Two { A, B }\npub fn t(a: &mut Two, b: &mut Two) -> i32 { 1 }\n',EQ%('&mut Two','&mut Two'))
case('F_onest','pub enum One { A }\npub fn t(a: &One) -> i32 { 1 }\n','fn t(a: &One) -> i32 { views *a; ensures address(a+1) == address(a) + 8u64; }\n')
case('T_onest','pub enum One { A }\npub fn t(a: &One) -> i32 { 1 }\n','fn t(a: &One) -> i32 { views *a; ensures address(a+1) == address(a); }\n')
case('F_onesz','pub enum One { A }\npub fn t(a: &One) -> i32 { 1 }\n','fn t(a: &One) -> i32 { views *a; ensures 0u64 < sizeof(One); }\n')
case('F_onesep','pub enum One { A }\npub fn t(a: &mut One, b: &mut u8) -> i32 { 1 }\n','fn t(a: &mut One, b: &mut u8) -> i32 { owns *a; owns *b; ensures separate(memory(*a), memory(*b)); }\n')
for n,ty,dec,st in [('u8','Option<u8>','',2),('u64','Option<u64>','',16),('vec','Vec<u8>','',24),('two','Two','pub enum Two { A, B }\n',1),('one','One','pub enum One { A }\n',0),('big','Big','pub enum Big { A(u64,u64,u64,u64,u64,u64,u64,u64), B }\n',72)]:
    u='' if dec else 'u::'
    case('T_st'+n,dec+f'pub fn t(a: &{ty}) -> i32 {{ 1 }}\n',f'fn {u}t(a: &{ty}) -> i32 {{ views *a; ensures address(a+1) == address(a) + {st}u64; }}\n')
    if st!=8: case('F_st'+n,dec+f'pub fn t(a: &{ty}) -> i32 {{ 1 }}\n',f'fn {u}t(a: &{ty}) -> i32 {{ views *a; ensures address(a+1) == address(a) + 8u64; }}\n')
    # struct with neighbour
    rs=dec+f'#[repr(C)]\npub struct H {{ pub p: u8, pub v: {ty}, pub q: u8, pub n: u64 }}\npub fn t(h: &mut H, v: {ty}) {{ h.v = v; }}\n'
    uh='' if dec else 'u::'
    case('T_fld'+n,rs,f'fn {u}t(h: &mut {uh}H, v: {ty}) {{ owns *h; ensures h.q == old(h.q); ensures h.p == old(h.p); ensures h.n == old(h.n); }}\n')
    for k in (0,1,2,3,8,9,16,17,24,32,40): case(f'X_fld{n}_{k}',rs,f'fn {u}t(h: &mut {uh}H, v: {ty}) {{ owns *h; ensures (h as (uint8 *))[{k}] == old((h as (uint8 *))[{k}]); }}\n')
    case('T_arr'+n,dec+f'pub fn t(a: &mut [{ty}; 3]) -> i32 {{ 1 }}\n',f'fn {u}t(a: &mut [{ty}; 3]) -> i32 {{ owns *a; ensures result == 1; }}\n')
    case('T_sl'+n,dec+f'pub fn t(a: &[{ty}]) -> usize {{ a.len() }}\n',f'fn {u}t(a: &[{ty}]) -> usize {{ views *a; ensures result == len(a); }}\n')
if __name__=='__main__': main()
