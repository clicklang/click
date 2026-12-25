from run import *
import run
# --- views of values of unknown size
R='resource seen<T>(v: T) { }\nresource held<T>(v: Option<T>) { }\nresource two<T>(v: T, w: T) { }\nresource w8(v: uint8) { }\nresource w64(v: uint64) { }\n'
def g(n,sig,body,cl,dec='',res=R):
  if 'Option' not in sig: res=res.replace('resource held<T>(v: Option<T>) { }\n','')
  csig=re.sub(r'\b(S|P|Q)<','u::\\1<',sig).replace('?Sized','')
  case(n,dec+f'pub fn t{sig} {{ {body} }}\n',res+f'fn u::t{csig} {{ {cl} }}\n')
g('T_look','<T>(x: &T)','','views *x; views seen<T>(*x);')
g('T_opt','<T>(x: &Option<T>)','','views *x; views held<T>(*x);')
g('F_none','<T>(x: &T)','','views seen<T>(*x);')
g('F_noneopt','<T>(x: &Option<T>)','','views held<T>(*x);')
g('F_other','<T>(x: &T, y: &T)','','views *x; views seen<T>(*y);')
g('F_othero','<T>(x: &Option<T>, y: &Option<T>)','','views *x; views held<T>(*y);')
g('F_tofromU','<T, U>(x: &T, y: &U)','','views *x; views seen<U>(*y);')
g('F_order','<T>(x: &T)','','views seen<T>(*x); views *x;')
g('F_optT','<T>(x: &T)','','views *x; views held<T>(*(x as (Option<T> *)));')
g('F_Topt','<T>(x: &Option<T>)','','views *x; views seen<T>(*(x as (T *)));')
g('F_U','<T, U>(x: &T, y: &U)','','views *x; views *y; views seen<U>(*(x as (U *)));')
g('F_next','<T>(x: &T)','','views *x; views seen<T>(x[1]);')
g('T_zero','<T>(x: &T)','','views *x; views seen<T>(x[0]);')
g('F_byte','<T>(x: &T)','','views *x; views w8((x as (uint8 *))[0]);')
g('F_byte8','<T>(x: &T)','','views *x; views w8((x as (uint8 *))[8]);')
g('F_word','<T>(x: &T)','','views *x; views w64((x as (uint64 *))[0]);')
g('F_wordo','<T>(x: &Option<T>)','','views *x; views w64((x as (uint64 *))[0]);')
g('F_smallview','<T>(x: &T)','','views (x as (uint8 *))[0..8]; views seen<T>(*x);')
g('F_smallview1','<T>(x: &T)','','views (x as (uint8 *))[0..1]; views seen<T>(*x);')
g('F_smallviewo','<T>(x: &Option<T>)','','views (x as (uint8 *))[0..8]; views held<T>(*x);')
g('F_smallown','<T>(x: &T)','','owns (x as (uint8 *))[0..8]; views seen<T>(*x);')
g('F_smallreq','<T>(x: &T)','','requires sizeof(T) == 16; views (x as (uint8 *))[0..8]; views seen<T>(*x);')
g('T_bigreq','<T>(x: &T)','','requires sizeof(T) == 8; views (x as (uint8 *))[0..8]; views seen<T>(*x);')
g('F_ownseen','<T>(x: &T)','','views *x; owns seen<T>(*x);')
g('F_dupown','<T: Copy>(x: &mut T, v: T)','*x = v;','owns *x; owns *x; ensures 0 == 1;')
g('F_ownview','<T: Copy>(x: &mut T, v: T)','*x = v;','views *x; ensures *x == v;')
g('F_ownview2','<T: Copy>(x: &mut T, v: T)','*x = v;','owns *x; views *x; ensures 0 == 1;')
g('F_dupinst','<T: Copy>(x: &mut T, v: T)','','views *x; owns seen<T>(*x); owns seen<T>(*x); ensures 0 == 1;')
g('T_dupviews','<T>(x: &T)','','views *x; views *x; views seen<T>(*x);')
# generic structs
S='pub struct S<T> { pub a: u32, pub v: T, pub b: u32 }\n'
g('T_field','<T>(x: &S<T>)','','views *x; views seen<T>(x.v);',S)
g('T_fieldv','<T>(x: &S<T>)','','views x.v; views seen<T>(x.v);',S)
g('F_fielda','<T>(x: &S<T>)','','views x.a; views seen<T>(x.v);',S)
g('F_fieldab','<T>(x: &S<T>)','','views x.a; views x.b; views seen<T>(x.v);',S)
RQ=R+'resource whole<T>(v: u::Q<T>) { }\n'
Q='pub struct Q<T> { pub v: T, pub w: T }\n'
g('F_vw','<T>(x: &Q<T>)','','views x.v; views seen<T>(x.w);',Q)
g('F_whole','<T>(x: &Q<T>)','','views x.v; views whole<T>(*x);',Q,RQ)
g('T_whole','<T>(x: &Q<T>)','','views *x; views whole<T>(*x);',Q,RQ)
g('T_both','<T>(x: &Q<T>)','','views x.v; views x.w; views two<T>(x.v, x.w);',Q)
# loads in bodies
g('T_ld','<T: Copy>(x: &T) -> T','*x','views *x; ensures result == *x;')
g('F_ld','<T: Copy>(x: &T, y: &T) -> T','*y','views *x; ensures result == *x;')
g('F_ld2','<T: Copy>(x: &T, y: &T) -> T','*y','views *x; views *y; ensures result == *x;')
g('T_ldo','<T: Copy>(x: &Option<T>) -> Option<T>','*x','views *x; ensures result == *x;')
g('F_ldo','<T: Copy>(x: &Option<T>, y: &Option<T>) -> Option<T>','*y','views *x; views *y; ensures result == *x;')
# stale values
g('F_st','<T: Copy>(x: &mut T, v: T) -> T','let o = *x; *x = v; *x','owns *x; ensures result == old(*x);')
g('T_st','<T: Copy>(x: &mut T, v: T) -> T','let o = *x; *x = v; o','owns *x; ensures result == old(*x);')
g('F_sto','<T: Copy>(x: &mut Option<T>, v: Option<T>) -> Option<T>','*x = v; *x','owns *x; ensures result == old(*x);')
g('F_stq','<T: Copy>(x: &mut Q<T>, v: T) -> T','x.v = v; x.v','owns *x; ensures result == old(x.v);',Q)
g('F_stq2','<T: Copy>(x: &mut Q<T>, v: T)','x.v = v;','owns *x; ensures *x == old(*x);',Q)
g('F_stq3','<T: Copy>(x: &mut Q<T>, v: T)','x.v = v;','owns x.v; views x.w; ensures x.w == v;',Q)
g('T_stq','<T: Copy>(x: &mut Q<T>, v: T)','x.v = v;','owns *x; ensures x.w == old(x.w); ensures x.v == v;',Q)
# calls: a view lent, then a write, then the view's old value
ST='pub fn put<T: Copy>(x: &mut T, v: T) { *x = v; }\npub fn get<T: Copy>(x: &T) -> T { *x }\n'
SC=R.replace('resource held<T>(v: Option<T>) { }\n','')+'fn u::put<T: Copy>(x: &mut T, v: T) { owns *x; ensures *x == v; }\nfn u::get<T: Copy>(x: &T) -> T { views *x; ensures result == *x; }\n'
for k,t,bad in (('gen','T',1),('opt','Option<T>',1)):
  for n,ens in (('T','ensures result == v;'),('F','ensures result == old(*x);')):
    case(f'{n}_call_{k}',ST+f'pub fn t<T: Copy>(x: &mut {t}, v: {t}) -> {t} {{ let o = get(x); put(x, v); get(x) }}\n',SC+f'fn u::t<T: Copy>(x: &mut {t}, v: {t}) -> {t} {{ owns *x; {ens} }}\n')
case('F_callweak',ST.replace('*x = v;','*x = v;')+'pub fn t<T: Copy>(x: &mut T, v: T) { put(x, v); }\n',SC.replace(' ensures *x == v;','')+'fn u::t<T: Copy>(x: &mut T, v: T) { owns *x; ensures *x == old(*x); }\n')
case('F_lend',ST+'pub fn t<T: Copy>(x: &mut T, v: T) { put(x, v); }\n',SC+'fn u::t<T: Copy>(x: &mut T, v: T) { views *x; ensures *x == v; }\n')
# a caller that does not hold the view
case('F_noview',ST+'pub fn t<T: Copy>(x: &T, y: &T) -> T { get(y) }\n',SC+'fn u::t<T: Copy>(x: &T, y: &T) -> T { views *x; ensures result == *x; }\n')
# resource state read through the view goes stale
RS='resource eq<T>(p: T*, v: T) { views *p; where *p == v; }\n'
case('F_stale',ST+'pub fn t<T: Copy>(x: &mut T, v: T) { put(x, v); }\n',SC+'fn u::t<T: Copy>(x: &mut T, v: T) { owns *x; views seen<T>(*x); ensures seen<T>(*x); ensures *x == old(*x); }\n')
# --- sizes
near('vecG','Vec<Option<Vec<u8>>>',24); near('obox','Option<Box<[u64; 4]>>',8); near('oboxv','Option<Box<Vec<u8>>>',8)
near('oo','Option<Option<bool>>',1); near('ochar','Option<char>',4); near('ou128','Option<u128>',32); near('res','Result<u32, u8>',8); near('tup','(u8, u64, u8)',16)
near('obs','Option<Box<[u8]>>',16); near('obd','Option<Box<str>>',16); near('orf',"Option<&'static u32>",8)
near('rc','std::rc::Rc<u32>',0) if 0 else None
near('nest','Wrap',24,'pub enum Wrap { A(Option<Box<u32>>, u64), B(u8) }\n')
near('algn','Al',16,'#[repr(align(16))]\npub enum Al { A, B }\n')
near('r8','E8',1,'#[repr(u8)]\npub enum E8 { A, B }\n'); near('r64','E64',8,'#[repr(u64)]\npub enum E64 { A, B }\n'); near('cc','Ec',16,'#[repr(C)]\npub enum Ec { A(u8), B(u64) }\n')
# generic option of box: 8 whatever T is; option of T unknown
for n,ty,k in (('T_gb','Option<Box<T>>',7),('F_gb','Option<Box<T>>',8),('T_gv','Vec<T>',23),('F_gv','Vec<T>',24),('F_go','Option<T>',7),('F_go0','Option<T>',0),('F_gt','(T, T)',1),('F_gov','Option<Vec<T>>',24)):
  case(n,f'pub fn t<T>(a: &mut {ty}, b: &mut u8) -> i32 {{ 1 }}\n',AP+f'fn u::t<T>(a: &mut {ty}, b: &mut u8) -> i32 {{ owns *a; owns *b; ensures b != (a as (uint8 *)) + {k}; }} by {{ {inside("a",k)} }}\n')
if __name__=='__main__': main()
