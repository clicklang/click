import sys
from lib import *
b=sys.argv[1] if len(sys.argv)>1 else 'cmas'
def r(*a): run(*a,b=b)
A='import click::rust::vec;\n'
# lengths
P="pub fn g(v: &mut Vec<u32>, x: u32) { v.push(x); }"
def L(n,body,cl,c,ret='usize',sig='',ks='',pre='',extra='',by=''): r(n,"%s\npub fn g(%s) -> %s { %s }"%(extra,sig,ret,body),['g'],'fn m::g(%s) -> %s { %s }%s\n'%(ks or sig,ret,cl,by),c)
L('cap_T','let v: Vec<u32> = Vec::with_capacity(7); v.len()','ensures result == 0u64;','true')
L('cap_F','let v: Vec<u32> = Vec::with_capacity(7); v.len()','ensures result == 7u64;','FALSE')
L('len_nobound','v.push(1); v.len()','ensures result == old(v.len()) + 1;','no bound: must refuse',sig='v: &mut Vec<u32>')
L('oob','v[i]','ensures 0 == 0;','no bound: must refuse','u32','v: &Vec<u32>, i: usize')
L('idx_T','v[i]','requires i < v.len(); ensures result == v[i];','true','u32','v: &Vec<u32>, i: usize')
L('stale','let a = v[0]; v.pop(); v.push(9); a','requires v.len() == 1u64; ensures result == v[0u64];','FALSE','u32','v: &mut Vec<u32>')
L('staleT','let a = v[0]; v.pop(); v.push(9); a','requires v.len() == 1u64; ensures result == old(v[0u64]);','true','u32','v: &mut Vec<u32>')
L('popunw','v.pop().unwrap()','ensures 0 == 0;','empty: must refuse','u32','v: &mut Vec<u32>')
L('popor_T','v.pop().unwrap_or(5)','requires v.len() == 0u64; ensures result == 5u32;','true','u32','v: &mut Vec<u32>')
L('popor_F','v.pop().unwrap_or(5)','requires v.len() == 0u64; ensures result == 6u32;','FALSE','u32','v: &mut Vec<u32>')
Z="#[derive(Clone, Copy)]\npub struct Z;"
ZP='let mut v: Vec<Z> = Vec::new(); v.push(Z); v.push(Z); v.pop(); v.len()'
L('zst_T',ZP,'ensures result == 1u64;','true',extra=Z)
L('zst_F',ZP,'ensures result == 0u64;','FALSE',extra=Z)
L('unit',"let mut v: Vec<()> = Vec::new(); v.push(()); v.len()",'ensures result == 1u64;','true')
# two borrowed vectors
S2='a: &mut Vec<u32>, b: &mut Vec<u32>'
L('two_T','a.push(1); b.len()','requires a.len() < 9u64; ensures result == old(b.len());','true',sig=S2)
L('two_F','a.push(1); b.len()','requires a.len() < 9u64; ensures result == old(b.len()) + 1;','FALSE',sig=S2)
L('two_G','a.push(1); b.len()','requires a.len() < 9u64; requires *a == *b; ensures result == a.len();','FALSE',sig=S2)
L('two_H','a.push(1); b.push(1); a.len()','requires a.len() < 9u64; requires *a == *b; ensures *a == *b;','true',sig=S2)
# loops
LP='let mut v = Vec::new(); let mut i = 0usize; while i < n { v.push(i); i += 1; } v.len()'
def LB(c): return ' by { step_until(loop(0).entry); loop { decreases n - i; invariant i <= n; invariant v.len() == %s; owns v; consumes_produces } step_until(function.exit); close(); }'%c
inv=lambda c:' by { step_until(loop(0).entry); loop { decreases n - i; invariant i <= n; invariant vec::len(v) == %s; owns v; owns Vec<usize>(v); } step_until(function.exit); close(); }'%c
r('loop_T',"pub fn g(n: usize) -> usize { %s }"%LP,['g'],A+'fn m::g(n: usize) -> usize { requires n < 100u64; ensures result == n; }'+inv('i')+'\n','true')
r('loop_F',"pub fn g(n: usize) -> usize { %s }"%LP,['g'],A+'fn m::g(n: usize) -> usize { requires n < 100u64; ensures result == n + 1; }'+inv('i + 1')+'\n','FALSE')
# old value of a by-value vector, double use
L('byv_F','v.push(3); v.len()','requires v.len() == 2u64; ensures result == 2u64;','FALSE',sig='mut v: Vec<u32>',ks='v: Vec<u32>')
L('byv_T','v.push(3); v.len()','requires v.len() == 2u64; ensures result == 3u64;','true',sig='mut v: Vec<u32>',ks='v: Vec<u32>')
# replacement through a reference
r('rep_T',"pub fn g(v: &mut Vec<u32>, w: Vec<u32>) { *v = w; }",['g'],'fn m::g(v: &mut Vec<u32>, w: Vec<u32>) { ensures *v == w; }\n','true')
r('rep_F',"pub fn g(v: &mut Vec<u32>, w: Vec<u32>) { *v = w; }",['g'],'fn m::g(v: &mut Vec<u32>, w: Vec<u32>) { owns *v; owns Vec<u32>(old(*v)); consumes Vec<u32>(w); produces Vec<u32>(*v); ensures *v == w; }\n','FALSE')
# contradiction from a contract pair that no vector meets
r('ax_F',"pub fn g(v: &Vec<u32>) -> usize { v.len() }",['g'],A+'fn m::g(v: &Vec<u32>) -> usize { ensures 0 == 1; }\n','FALSE')
r('maxlen',"pub fn g(v: &mut Vec<u8>) { v.push(1); }",['g'],'fn m::g(v: &mut Vec<u8>) { requires v.len() == 18446744073709551615u64; ensures 0 == 0; }\n','must refuse')
