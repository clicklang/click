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
two('ow_T','ensures result == y;','true','have *b == y;')
two('ow_F','ensures result == x;','FALSE','')
two('ow_G','ensures result == x;','FALSE','have *left == x; have b == left;')
two('ow_H','ensures result == y + 1;','FALSE','')
W="pub struct W { v: Vec<Option<Box<u32>>> }\n"
two('st_T','ensures result == y;','true','have *b == y;','{ let w = W { v }; }',decl=W)
two('st_F','ensures result == x;','FALSE','',mid='{ let w = W { v }; }',decl=W)
# a fresh box after the vector holding `left` is freed: its address may be left's
N='let c = Box::new(*b);'
two('fr_T','ensures result == y;','true','have *b == y;','drop(v); '+N+' let q = *c; ','q')
two('fr_F','ensures result == y;','FALSE lemma','have *b == y; step(); step(); step(); step(); step(); step(); step(); have (c as (uint32 *)) != (left as (uint32 *));','drop(v); '+N+' let q = *c; ','q')
two('fs_F','ensures result == y;','FALSE lemma','have *b == y; step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); have (c as (uint32 *)) != (left as (uint32 *));','{ let w = W { v }; } '+N+' let q = *c; ','q',decl=W)
