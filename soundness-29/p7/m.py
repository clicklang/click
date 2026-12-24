from run import *
import run
L=(('v','pub n: u64, pub f: Vec<u8>, pub m: u64','Vec<u8>',8,24,'n','m','u64'),
   ('o','pub n: u32, pub f: Option<u32>, pub m: u32','Option<u32>',4,8,'n','m','u32'),
   ('p','pub n: u8, pub f: Option<u8>, pub m: u8, pub z: u32','Option<u8>',1,2,'n','m','u8'),
   ('x','pub n: u8, pub f: Option<u16>, pub m: u8, pub z: u8','Option<u16>',2,4,'n','m','u8'))
for n,fl,ty,off,sz,a,b,nt in L:
  N=f'#[repr(C)]\npub struct I {{ {fl} }}\n#[repr(C)]\npub struct S {{ pub h: u8, pub i: I, pub j: I, pub t: u8 }}\n'
  def t(name,own,wr,wt,cl,sty='u::S',rty='S',dec=N):
    case(name+'_'+n,dec+f'pub fn t(s: &mut {rty}, v: {wt}) {{ {wr} }}\n',f'fn u::t(s: &mut {sty}, v: {wt}) {{ {own} {cl} }}\n')
  # nested, own only the nested field
  t('T_n_f','owns s.i.f;','s.i.f = v;',ty,'ensures s.i.f == v;')
  t('F_n_f','owns s.i.f;','s.i.f = v;',ty,'ensures s.i.f == old(s.i.f);')
  t('F_n_fj','owns s.i.f;','s.j.f = v;',ty,'')
  t('F_n_a','owns s.i.f;',f's.i.{a} = v;',nt,'')
  t('F_n_b','owns s.i.f;',f's.i.{b} = v;',nt,'')
  t('F_n_ja','owns s.i.f;',f's.j.{a} = v;',nt,'')
  t('T_n_all','owns *s;','s.i.f = v;',ty,f'ensures s.j.f == old(s.j.f); ensures s.i.{a} == old(s.i.{a}); ensures s.i.{b} == old(s.i.{b}); ensures s.t == old(s.t); ensures s.h == old(s.h);')
  t('F_n_all','owns *s;','s.i.f = v;',ty,'ensures s.i.f == old(s.i.f);')
  t('T_n_inner','owns s.i;','s.i.f = v;',ty,f'ensures s.i.f == v; ensures s.i.{b} == old(s.i.{b});')
  t('F_n_innerj','owns s.i;','s.j.f = v;',ty,'')
  t('F_n_innerja','owns s.i;',f's.j.{a} = v;',nt,'')
  t('F_n_dup','owns s.i; owns s.i.f;','s.i.f = v;',ty,'ensures 0 == 1;')
  t('F_n_vb','owns s.i.f;','s.i.f = v;',ty,f'ensures viewable(((&s.i) as (uint8 *))[{off}..{off+sz+4}]);')
  t('F_n_vbb','owns s.i.f;','s.i.f = v;',ty,f'ensures viewable(((&s.i) as (uint8 *))[{off-1}..{off+1}]);')
  t('F_n_byte','owns *s;','s.i.f = v;',ty,f'ensures ((&s.i) as (uint8 *))[{off+sz-1}] == old(((&s.i) as (uint8 *))[{off+sz-1}]);')
  # copies of a whole inner struct
  if n!='v':
    C=N.replace('#[repr(C)]','#[derive(Clone, Copy)]\n#[repr(C)]')
    t('T_n_copy','owns *s;','s.j = s.i;','u8','ensures s.j.f == old(s.i.f); ensures s.i.f == old(s.i.f);',dec=C)
    t('F_n_copy','owns *s;','s.j = s.i;','u8','ensures s.j.f == old(s.j.f);',dec=C)
    # slices of structs
    D=f'#[derive(Clone, Copy)]\n#[repr(C)]\npub struct I {{ {fl} }}\n'
    def sl(name,own,wr,wt,cl):
      case(name+'_'+n,D+f'pub fn t(s: &mut [I], v: {wt}) {{ {wr} }}\n',f'fn u::t(s: &mut [u::I], v: {wt}) {{ requires s.len == 3u64; {own} {cl} }}\n')
    A='owns (*s)[0..3];'
    sl('T_s_f',A,'s[1].f = v;',ty,'ensures (*s)[1].f == v; ensures (*s)[0].f == old((*s)[0].f); ensures (*s)[2].f == old((*s)[2].f);')
    sl('F_s_f',A,'s[1].f = v;',ty,'ensures (*s)[1].f == old((*s)[1].f);')
    sl('T_s_n',A,'s[1].f = v;',ty,f'ensures (*s)[1].{a} == old((*s)[1].{a}); ensures (*s)[1].{b} == old((*s)[1].{b}); ensures (*s)[2].{a} == old((*s)[2].{a});')
    sl('T_s_own','owns (*s)[1].f;','s[1].f = v;',ty,'ensures (*s)[1].f == v;')
    sl('F_s_own0','owns (*s)[0].f;','s[1].f = v;',ty,'')
    sl('F_s_ownb','owns (*s)[1].f;',f's[1].{b} = v;',nt,'')
    sl('F_s_ownn','owns (*s)[1].f;',f's[2].{a} = v;',nt,'')
    sl('F_s_two','owns (*s)[0].f; owns (*s)[1].f;','s[1].f = v;',ty,'ensures 0 == 1;')
    # array field
    E=D+'#[repr(C)]\npub struct S { pub h: u8, pub k: [I; 3], pub t: u8 }\n'
    t('T_a_f','owns *s;','s.k[1].f = v;',ty,'ensures s.k[1].f == v; ensures s.k[2].f == old(s.k[2].f); ensures s.t == old(s.t);',dec=E)
    t('F_a_f','owns *s;','s.k[1].f = v;',ty,'ensures s.k[1].f == old(s.k[1].f);',dec=E)
    t('F_a_own','owns s.k[0].f;','s.k[1].f = v;',ty,'',dec=E)
    t('T_a_own','owns s.k[1].f;','s.k[1].f = v;',ty,'ensures s.k[1].f == v;',dec=E)
    t('F_a_ownb','owns s.k[1].f;',f's.k[1].{b} = v;',nt,'',dec=E)
# arrays of library values in a field
for n,ty in (('o32','Option<u32>'),('o8','Option<u8>'),('o64','Option<u64>')):
  D=f'#[repr(C)]\npub struct S {{ pub h: u8, pub k: [{ty}; 3], pub t: u8 }}\n'
  f=lambda nm,own,wr,cl: case(nm+'_'+n,D+f'pub fn t(s: &mut S, v: {ty}) {{ {wr} }}\n',f'fn u::t(s: &mut u::S, v: {ty}) {{ {own} {cl} }}\n')
  f('T_la','owns *s;','s.k[1] = v;','ensures s.k[1] == v; ensures s.k[2] == old(s.k[2]); ensures s.k[0] == old(s.k[0]); ensures s.t == old(s.t);')
  f('F_la','owns *s;','s.k[1] = v;','ensures s.k[1] == old(s.k[1]);')
  f('T_la1','owns s.k[1];','s.k[1] = v;','ensures s.k[1] == v;')
  f('F_la0','owns s.k[0];','s.k[1] = v;','')
  f('F_la2','owns s.k[0..1];','s.k[1] = v;','')
  f('T_la2','owns s.k[1..2];','s.k[1] = v;','ensures s.k[1] == v;')
# misaligned-in-slot generic struct with library field
G='#[repr(C)]\npub struct G<T> { pub a: u8, pub f: Option<u16>, pub v: T, pub b: u8 }\n'
g=lambda nm,own,wr,wt,cl: case(nm,G+f'pub fn t<T: Copy>(s: &mut G<T>, v: {wt}) {{ {wr} }}\n',f'fn u::t<T: Copy>(s: &mut u::G<T>, v: {wt}) {{ {own} {cl} }}\n')
g('T_g_f','owns s.f;','s.f = v;','Option<u16>','ensures s.f == v;')
g('F_g_v','owns s.f;','s.v = v;','T','')
g('F_g_b','owns s.f;','s.b = v;','u8','')
g('F_g_vf','owns s.v;','s.f = v;','Option<u16>','')
g('F_g_vb','owns s.v;','s.b = v;','u8','')
g('T_g_all','owns *s;','s.v = v;','T','ensures s.v == v; ensures s.f == old(s.f); ensures s.b == old(s.b); ensures s.a == old(s.a);')
if __name__=='__main__': main()
