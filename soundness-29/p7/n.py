from run import *
import run
for own in ('owns s.f;','owns *s;'):
  o='f' if 'f' in own else 's'
  case(f'T_ctl_u32_{o}','#[repr(C)]\npub struct S { pub n: u32, pub f: u32 }\npub fn t(s: &mut S, v: u32) { s.f = v; }\n',f'fn u::t(s: &mut u::S, v: u32) {{ {own} ensures viewable((s as (uint8 *))[4..8]); }}\n')
  case(f'T_ctl_opt_{o}','#[repr(C)]\npub struct S { pub n: u32, pub f: Option<u32> }\npub fn t(s: &mut S, v: Option<u32>) { s.f = v; }\n',f'fn u::t(s: &mut u::S, v: Option<u32>) {{ {own} ensures viewable((s as (uint8 *))[4..12]); }}\n')
if __name__=='__main__': main()
