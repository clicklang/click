import sys
from lib import *
b=sys.argv[1] if len(sys.argv)>1 else 'cmas'
def r(*a): run(*a,b=b)
A='import click::rust::vec;\n'
def lp(n,rs,sig,cl,inv,c,dec='n - i',ret=' -> usize',tail=''):
    r(n,"pub fn g(%s)%s { %s }"%(sig,ret,rs),['g'],A+'fn m::g(%s)%s { %s } by { step_until(loop(0).entry); loop { decreases %s; %s } %s step_until(function.exit); close(); }\n'%(sig,ret,cl,dec,inv,tail),c)
PS='let mut i = 0usize; while i < n { v.push(i); i += 1; } v.len()'
sg='v: &mut Vec<usize>, n: usize'; R='requires n < 100u64; requires v.len() == 0u64; '
I='invariant i <= n; invariant n < 100u64; invariant vec::len(*v) == %s; owns *v; owns Vec<usize>(*v);'
lp('pl_T',PS,sg,R+'ensures result == n;',I%'i','true')
lp('pl_F',PS,sg,R+'ensures result == n + 1;',I%'i','FALSE')
lp('pl_G',PS,sg,R+'ensures result == n + 1;',I%'i + 1','FALSE')
lp('pl_H',PS,sg,R+'ensures *v == old(*v);',I%'i','FALSE')
lp('pl_I',PS,sg,R+'ensures *v == old(*v);','invariant i <= n; invariant n < 100u64;','FALSE(no owner in loop)')
lp('pl_J',PS,sg,R+'ensures *v == old(*v);','invariant i <= n; invariant n < 100u64; owns *v;','FALSE(slot only)')
lp('pl_K',PS,sg,R+'ensures *v == old(*v);','invariant i <= n; invariant n < 100u64; owns Vec<usize>(*v);','FALSE(owner only)')
PP='while v.len() > 0 { v.pop(); } v.len()'; s2='v: &mut Vec<usize>'
lp('pp_T',PP,s2,'ensures result == 0u64;','owns *v; owns Vec<usize>(*v);','true','vec::len(*v)')
lp('pp_F',PP,s2,'ensures result == old(v.len());','owns *v; owns Vec<usize>(*v);','FALSE','vec::len(*v)')
lp('pp_G',PP,s2,'ensures *v == old(*v);','owns *v; owns Vec<usize>(*v);','FALSE','vec::len(*v)')
# moved into the vector inside a loop, and a push that may move the buffer
lp('pr_T','let a = v[0]; let mut i = 0usize; while i < n { v.push(i); i += 1; } v[0] - a',sg,'requires n < 100u64; requires v.len() == 1u64; ensures result == 0u64;','invariant i <= n; invariant n < 100u64; invariant vec::len(*v) == i + 1; invariant vec::get(*v, 0u64) == a; owns *v; owns Vec<usize>(*v);','true')
lp('pr_F','let a = v[0]; let mut i = 0usize; while i < n { v.push(i); i += 1; } v[0] - a',sg,'requires n < 100u64; requires v.len() == 1u64; ensures result == 1u64;','invariant i <= n; invariant n < 100u64; invariant vec::len(*v) == i + 1; invariant vec::get(*v, 0u64) == a; owns *v; owns Vec<usize>(*v);','FALSE')
# boxes: push, change nothing, pop, read
BX="pub fn g(x: u32) -> u32 { let mut v = Vec::new(); v.push(Box::new(x)); v.push(Box::new(9)); let b = v.pop().unwrap(); *b }"
r('bx_9',BX,['g'],'fn m::g(x: u32) -> u32 { requires x == 3u32; ensures result == 9u32; }\n','true')
r('bx_3',BX,['g'],'fn m::g(x: u32) -> u32 { requires x == 3u32; ensures result == 3u32; }\n','FALSE')
# the box's address kept in a contract after a second push
MV="pub fn g(v: &mut Vec<Box<u32>>, b: Box<u32>) { v.push(b); }"
r('pb_T',MV,['g'],'fn m::g(v: &mut Vec<Box<u32>>, b: Box<u32>) { requires v.len() < 9u64; ensures v.len() == old(v.len()) + 1; }\n','true')
r('pb_F',MV,['g'],'fn m::g(v: &mut Vec<Box<u32>>, b: Box<u32>) { owns *v; consumes Vec<Box<u32>>(*v); produces Vec<Box<u32>>(*v); owns Box<u32>(b); requires v.len() < 9u64; ensures v.len() == old(v.len()) + 1; }\n','FALSE')
r('eqv_F',"pub fn g(v: &mut Vec<Box<u32>>) { let mut b = v.pop().unwrap(); *b = 7; v.push(b); }",['g'],'fn m::g(v: &mut Vec<Box<u32>>) { requires v.len() == 1u64; ensures *v == old(*v); }\n','addresses equal: decide')
