import sys
from lib import *
b=sys.argv[1] if len(sys.argv)>1 else 'cmas'
def r(*a): run(*a,b=b)
NE='have (c as *mut u32) != (a as *mut u32);'
def one(n,mid,c,at,extra,decl=''):
    r(n,decl+"pub fn g(x: u32) -> u32 { let a = Box::new(x); %s let c = Box::new(5); let q = *c; q }"%mid,['g'],'fn m::g(x: u32) -> u32 { ensures result == 5u32; } by { step_until(statement(%d).entry); %s step_until(function.exit); close(); }\n'%(at,extra),c)
one('dir_T','drop(a);','true',3,'')
one('dir_F','drop(a);','FALSE lemma',3,NE)
one('live_C','','true lemma',2,NE)
one('opt_F','let o = Some(a); drop(o);','FALSE lemma',4,NE)
