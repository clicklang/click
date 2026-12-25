import sys
from lib import *
b=sys.argv[1] if len(sys.argv)>1 else 'cmas'
def r(*a): run(*a,b=b)
A='import click::rust::vec;\n'
OB='Option<Box<u32>>'
def two(n,cl,c,tail='',mid='drop(v);',ret='*b',rt='u32',decl=''):
    r(n,decl+"pub fn g(x: u32, y: u32) -> %s { let mut v = Vec::new(); v.push(Some(Box::new(x))); v.push(Some(Box::new(y))); let b = v.pop().unwrap().unwrap(); %s %s }"%(rt,mid,ret),['g'],A+'''fn m::g(x: u32, y: u32) -> %s { %s } by {
 step_until(statement(1).call(0).entry); have v == statement(0).call(0).result; have vec::len(v) == 0u64;
 let { result: left } = step(); have *left == x; fold(Box<u32>(left));
 step_until(statement(1).call(1).entry); fold(OB(OB::Some(left)));
 step_until(statement(2).call(0).entry); have vec::len(v) == 1u64; have vec::get(v, 0u64) == OB::Some(left);
 let { result: right } = step(); have *right == y; fold(Box<u32>(right));
 step_until(statement(2).call(1).entry); fold(OB(OB::Some(right)));
 let full = statement(3).call(0).entry; step_until(full);
 have vec::len(v) == 2u64; have vec::get(v, 1u64) == OB::Some(right); have 0u64 < vec::len(v); step();
 have vec::len(v) == vec::len(at(full, v)) - 1; have vec::len(v) == 1u64;
 have statement(3).call(0).result == Option<OB>::Some(vec::get(at(full, v), vec::len(v)));
 have statement(3).call(0).result == Option<OB>::Some(OB::Some(right));
 step_until(statement(3).call(2).entry); have statement(3).call(1).result == OB::Some(right);
 step_until(statement(4).entry); have b == right; unfold(Box<u32>(b)); %s step_until(function.exit); }
'''.replace('OB',OB)%(rt,cl,tail),c)
W="pub struct W { v: Vec<Option<Box<u32>>> }\n"
N='let c = Box::new(*b);'
H='have *b == y; step_until(statement(6).entry); '
NE='have (c as *mut u32) != (left as *mut u32);'
for nm,mid,d in (('fr','drop(v); ',''),('fs','{ let w = W { v }; } ',W)):
    two(nm+'_T','ensures result == y;','true',H,mid+N+' let q = *c; ','q',decl=d)
    two(nm+'_F','ensures result == y;','FALSE lemma',H+NE,mid+N+' let q = *c; ','q',decl=d)
    two(nm+'_C','ensures result == y;','true lemma (b is alive)',H+'have (c as *mut u32) != (b as *mut u32);',mid+N+' let q = *c; ','q',decl=d)
    two(nm+'_P','ensures result == y;','true lemma (b,left)','have *b == y; have (b as *mut u32) != (left as *mut u32);',mid+N+' let q = *c; ','q',decl=d)
