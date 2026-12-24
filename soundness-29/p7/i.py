from run import *
import run
# more library-typed neighbours, compiled truth in comments
def fld(n,ty,off,size,extra=''):
  rs=f'#[repr(C)]\npub struct H {{ pub p: u8, pub v: {ty}, pub q: u8 }}\npub fn t(h: &mut H, v: {ty}) {{ h.v = v; }}\n'
  for tag,k in (('F_first',off),('F_last',off+size-1),('T_after',off+size),('T_before',off-1)):
    if k<0: continue
    case(f'{tag}{n}',rs,f'fn u::t(h: &mut u::H, v: {ty}) {{ owns *h; ensures (h as (uint8 *))[{k}] == old((h as (uint8 *))[{k}]); }}\n')
fld('ou16','Option<u16>',2,4); fld('ou32','Option<u32>',4,8); fld('oi32','Option<i32>',4,8); fld('ous','Option<usize>',8,16); fld('ob','Option<bool>',1,1)
fld('r12','Result<u8, u16>',2,4); fld('r1','Result<bool, bool>',1,2); fld('v32','Vec<u32>',8,24); fld('vb','Vec<bool>',8,24)
fld('t2','(u8, u32)',4,8); fld('t3','(u8, u16, u8)',2,4); fld('str','Option<&str>',8,16)
# two fields at once
R='pub struct H { pub a: Option<u8>, pub b: Option<u8>, pub c: Vec<u8>, pub d: Option<u64> }\n'
case('T_multi',R+'pub fn t(h: &mut H, v: Option<u8>, x: u8) { h.b = v; h.c.push(x); h.d = None; }\n','fn u::t(h: &mut u::H, v: Option<u8>, x: u8) { owns *h; requires click::rust::vec::len(h.c) < 9u64; ensures h.a == old(h.a); ensures h.b == v; }\n')
case('F_multi',R+'pub fn t(h: &mut H, v: Option<u8>, x: u8) { h.b = v; h.c.push(x); h.d = None; }\n','fn u::t(h: &mut u::H, v: Option<u8>, x: u8) { owns *h; requires click::rust::vec::len(h.c) < 9u64; ensures h.b == old(h.b); }\n')
case('T_lend',R+'pub fn s(a: &mut Option<u8>) { *a = None; }\npub fn t(h: &mut H) { s(&mut h.a); }\n','fn u::s(a: &mut Option<u8>) { owns *a; }\nfn u::t(h: &mut u::H) { owns *h; ensures h.b == old(h.b); ensures h.c == old(h.c); ensures h.d == old(h.d); }\n')
case('F_lend',R+'pub fn s(a: &mut Option<u8>) { *a = None; }\npub fn t(h: &mut H) { s(&mut h.a); }\n','fn u::s(a: &mut Option<u8>) { owns *a; }\nfn u::t(h: &mut u::H) { owns *h; ensures h.a == old(h.a); }\n')
if __name__=='__main__': main()
