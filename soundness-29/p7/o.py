from run import *
import run
def en(name,words,extra=''): return f'pub enum {name} {{ A({",".join(["[u64;"+str(words)+"]"]) if words>8 else ",".join(["u64"]*words)}), B{extra} }}\n'
# sizes: tag 8 + payload
SZ=[(8,72),(9,80),(15,128),(16,136),(500,4008),(511,4096),(512,4104),(1000,8008)]
def dec(w,nm='Big'): return f'pub enum {nm} {{ A({", ".join(["u64"]*w)}), B }}\n'
import sys; sys.setrecursionlimit(10000)
for w,s in SZ:
  D=dec(w); st=D+'pub fn t(a: &mut Big, v: Big) { *a = v; }\n'; h='fn t(a: &mut Big, v: Big) '
  case(f'T_st_{s}',st,h+'{ owns *a; ensures *a == v; }\n')
  case(f'F_st_{s}',st,h+'{ owns *a; ensures *a == old(*a); }\n')
  case(f'T_sz_{s}',st,h+f'{{ owns *a; ensures sizeof(Big) == {s}u64; }}\n')
  case(f'F_sz_{s}',st,h+f'{{ owns *a; ensures sizeof(Big) == {s-8}u64; }}\n')
  for k in (0,7,8,63,64,65,s-8,s-1):
    case(f'F_by{k}_{s}',st,h+f'{{ owns *a; requires sizeof(Big) == {s}u64; ensures (a as (uint8 *))[{k}] == old((a as (uint8 *))[{k}]); }}\n')
  case(f'F_bk_{s}',st,h+f'{{ owns *a; requires (a as (uint8 *))[{s-1}] == 5u8; ensures (a as (uint8 *))[{s-1}] == 5u8; }}\n')
  case(f'F_w_{s}',st,h+f'{{ owns *a; ensures (a as (uint64 *))[{s//8-1}] == old((a as (uint64 *))[{s//8-1}]); }}\n')
  near(f'nr_{s}','Big',s,D)
  # disjoint others
  two=D+'pub fn t(a: &mut Big, b: &mut Big, v: Big) { *a = v; }\n'
  case(f'T_two_{s}',two,'fn t(a: &mut Big, b: &mut Big, v: Big) { owns *a; owns *b; ensures *b == old(*b); ensures *a == v; }\n')
  case(f'F_two_{s}',two,'fn t(a: &mut Big, b: &mut Big, v: Big) { owns *a; owns *b; ensures *a == old(*a); }\n')
  case(f'F_twoown_{s}',two,'fn t(a: &mut Big, b: &mut Big, v: Big) { owns *b; }\n')
  # byte pointer elsewhere
  by=D+'pub fn t(a: &mut Big, b: &mut u8, v: Big) -> u8 { *b = 3; *a = v; *b }\n'
  case(f'T_byte_{s}',by,'fn t(a: &mut Big, b: &mut u8, v: Big) -> u8 { owns *a; owns *b; ensures result == 3u8; }\n')
  case(f'F_byte_{s}',by,'fn t(a: &mut Big, b: &mut u8, v: Big) -> u8 { owns *a; ensures result == 3u8; }\n')
  # fields side by side
  R=D+'#[repr(C)]\npub struct H { pub p: u64, pub x: Big, pub y: Big, pub q: u64 }\n'
  def f(nm,wr,ty,cl): case(nm+f'_{s}',R+f'pub fn t(h: &mut H, v: {ty}) {{ {wr} }}\n',f'fn t(h: &mut H, v: {ty}) {{ {cl} }}\n')
  f('T_hx','h.x = v;','Big','owns *h; ensures h.x == v; ensures h.y == old(h.y); ensures h.p == old(h.p); ensures h.q == old(h.q);')
  f('T_hy','h.y = v;','Big','owns *h; ensures h.y == v; ensures h.x == old(h.x); ensures h.p == old(h.p); ensures h.q == old(h.q);')
  f('F_hx','h.x = v;','Big','owns *h; ensures h.x == old(h.x);')
  f('F_hyl','h.y = v;','Big',f'owns *h; ensures (h as (uint8 *))[{8+2*s-1}] == old((h as (uint8 *))[{8+2*s-1}]);')
  f('F_hyf','h.y = v;','Big',f'owns *h; ensures (h as (uint8 *))[{8+s}] == old((h as (uint8 *))[{8+s}]);')
  f('F_hyl2','h.x = v;','Big',f'owns *h; ensures (h as (uint8 *))[{8+s-1}] == old((h as (uint8 *))[{8+s-1}]);')
  f('F_hown','h.y = v;','Big','owns h.x;'); f('F_hownq','h.q = v;','u64','owns h.y;'); f('F_hownp','h.p = v;','u64','owns h.x;')
  f('F_hoverlap','h.x = v;','Big','owns *h; owns h.x; ensures 0 == 1;')
  f('F_off','h.q = v;','u64',f'owns *h; ensures address(&h.q) == address(h) + {8+2*s-8}u64;')
  f('F_seq','h.q = 7; h.y = v; h.x = B0(h);'.replace(' h.x = B0(h);',''),'Big','owns *h; ensures h.q == old(h.q);')
  f('T_seq','h.q = 7; h.y = v; h.p = 9;','Big','owns *h; ensures h.q == 7u64; ensures h.p == 9u64; ensures h.y == v; ensures h.x == old(h.x);')
  # calls, loops
  cc=D+'pub fn s(a: &mut Big, v: Big) { *a = v; }\npub fn t(a: &mut Big, b: &mut Big, v: Big) { s(a, v); }\n'; cs='fn s(a: &mut Big, v: Big) { owns *a; }\nfn t(a: &mut Big, b: &mut Big, v: Big) '
  case(f'T_call_{s}',cc,cs+'{ owns *a; owns *b; ensures *b == old(*b); }\n')
  case(f'F_call_{s}',cc,cs+'{ owns *a; owns *b; ensures *a == old(*a); }\n')
  case(f'F_callb_{s}',cc,cs+f'{{ owns *a; owns *b; ensures (a as (uint8 *))[{s-1}] == old((a as (uint8 *))[{s-1}]); }}\n')
# small and very large in one program
D=dec(511)+'pub enum Two { A, B }\n'
m=D+'pub fn t(a: &mut Big, b: &mut Two, c: &mut Option<u8>, d: &mut u8, v: Big, w: Two) { *b = w; *a = v; *d = 1; }\n'; mh='fn t(a: &mut Big, b: &mut Two, c: &mut Option<u8>, d: &mut u8, v: Big, w: Two) '
A='owns *a; owns *b; owns *c; owns *d; '
case('T_mix',m,mh+'{ '+A+'ensures *a == v; ensures *b == w; ensures *c == old(*c); ensures *d == 1u8; }\n')
case('F_mixb',m,mh+'{ '+A+'ensures *b == old(*b); }\n')
case('F_mixd',m,mh+'{ '+A+'ensures *d == old(*d); }\n')
case('F_mixa',m,mh+'{ '+A+'ensures (a as (uint8 *))[4095] == old((a as (uint8 *))[4095]); }\n')
case('F_mixc',m,mh+'{ owns *a; owns *b; views *c; owns *d; ensures *d == 0u8; }\n')
if __name__=='__main__': main()
