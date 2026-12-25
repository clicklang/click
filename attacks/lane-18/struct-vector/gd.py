import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
D="pub struct W<T> { x: T }\nimpl<T> Drop for W<T> { fn drop(&mut self) {} }\n"
for dn,dc in (('',''),('c','impl Drop for m::W<T> {\n fn drop(&mut self) { }\n}\n'),('e','impl<T> Drop for m::W<T> {\n fn drop(&mut self) { }\n}\n')):
    r('gt_F'+dn,D+"pub fn g<T>(x: T) { let w = W { x }; }",['g'],dc+'fn m::g<T>(x: T) { owns T(x); ensures 0 == 0; }\n','FALSE')
    r('gt_T'+dn,D+"pub fn g<T>(x: T) { let w = W { x }; }",['g'],dc+'fn m::g<T>(x: T) { consumes T(x); ensures 0 == 0; }\n','true')
    r('gb_F'+dn,D+"pub fn g(x: Box<u32>) { let w = W { x }; }",['g'],dc+'fn m::g(x: Box<u32>) { owns Box<u32>(x); ensures 0 == 0; }\n','FALSE')
