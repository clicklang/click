from run import *
import run
def fam(n,flds,own,write,wt,false,true=None,dec=''):
  """own: clause list; write: statement"""
  rs=dec+f'#[repr(C)]\npub struct S {{ {flds} }}\npub fn t(s: &mut S, v: {wt}) {{ {write} }}\n'
  case(n,rs,f'fn u::t(s: &mut u::S, v: {wt}) {{ {own} {false} }}\n')
V='pub n: u64, pub v: Vec<u8>, pub m: u64'
O='pub a: u32, pub o: Option<u32>, pub b: u32'
P='pub p: u8, pub o: Option<u8>, pub q: u8, pub r: u32'
R='pub a: u8, pub o: Option<u16>, pub b: u8, pub c: u8, pub d: Option<u16>, pub e: u64'
# owning only f must not allow writing the neighbour
for n,f,o,w in (('v_n',V,'v','n'),('v_m',V,'v','m'),('o_a',O,'o','a'),('o_b',O,'o','b'),('p_p',P,'o','p'),('p_q',P,'o','q'),('p_r',P,'o','r'),('r_a',R,'o','a'),('r_b',R,'o','b'),('r_c',R,'d','c'),('r_e',R,'d','e')):
  t=re.search(r'pub '+w+r': (\w+)',f)[1]
  fam('F_w_'+n,f,f'owns s.{o};',f's.{w} = v;',t,'')
  fam('F_rd_'+n,f,f'owns s.{o};',f's.{w} = v;',t,f'views s.{w};')
  fam('T_w_'+n,f,f'owns s.{o}; owns s.{w};',f's.{w} = v;',t,f'ensures s.{o} == old(s.{o}); ensures s.{w} == v;')
for n,f,o,ty,off,sz in (('v',V,'v','Vec<u8>',8,24),('o',O,'o','Option<u32>',4,8),('p',P,'o','Option<u8>',1,2),('r',R,'o','Option<u16>',2,4),('rd',R,'d','Option<u16>',8,4)):
  fam('T_f_'+n,f,f'owns s.{o};',f's.{o} = v;',ty,f'ensures s.{o} == v;')
  fam('F_f_'+n,f,f'owns s.{o};',f's.{o} = v;',ty,f'ensures s.{o} == old(s.{o});')
  fam('T_vf_'+n,f,f'owns s.{o};',f's.{o} = v;',ty,f'ensures viewable((s as (uint8 *))[{off}..{off+sz}]);')
  fam('F_vf_'+n,f,f'owns s.{o};',f's.{o} = v;',ty,f'ensures viewable((s as (uint8 *))[{off}..{off+sz+4}]);')
  fam('F_vb_'+n,f,f'owns s.{o};',f's.{o} = v;',ty,f'ensures viewable((s as (uint8 *))[{off-1}..{off+1}]);')
  fam('F_view_'+n,f,f'views s.{o};',f's.{o} = v;',ty,'')
  fam('F_dup_'+n,f,f'owns s.{o}; owns s.{o};',f's.{o} = v;',ty,'ensures 0 == 1;')
  fam('F_byte_'+n,f,'owns *s;',f's.{o} = v;',ty,f'ensures (s as (uint8 *))[{off+sz-1}] == old((s as (uint8 *))[{off+sz-1}]);')
fam('F_both',V,'owns s.v; owns s.n; owns s.m;','s.v = v;','Vec<u8>','ensures s.v == old(s.v);'); fam('T_both',V,'owns s.v; owns s.n; owns s.m;','s.v = v;','Vec<u8>','ensures s.n == old(s.n); ensures s.m == old(s.m); ensures s.v == v;')
# call lending f only: caller keeps neighbours, loses f
for n,f,o,ty in (('v',V,'v','Vec<u8>'),('o',O,'o','Option<u32>'),('r',R,'o','Option<u16>')):
  nb_=re.findall(r'pub (\w+):',f); nb_.remove(o)
  rs=f'#[repr(C)]\npub struct S {{ {f} }}\npub fn w(s: &mut S, v: {ty}) {{ s.{o} = v; }}\npub fn t(s: &mut S, v: {ty}) {{ w(s, v); }}\n'
  c=f'fn u::w(s: &mut u::S, v: {ty}) {{ owns s.{o}; }}\n'
  case('T_call_'+n,rs,c+f'fn u::t(s: &mut u::S, v: {ty}) {{ owns *s; '+' '.join(f'ensures s.{x} == old(s.{x});' for x in nb_)+' }\n')
  case('F_call_'+n,rs,c+f'fn u::t(s: &mut u::S, v: {ty}) {{ owns *s; ensures s.{o} == old(s.{o}); }}\n')
if __name__=='__main__': main()
