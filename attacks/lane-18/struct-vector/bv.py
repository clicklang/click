import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
D="pub struct W { b: Box<u32>, v: Vec<u32> }\n"
G="pub fn g(b: Box<u32>, v: Vec<u32>) { let w = W { b, v }; }"
def glue(cl): return 'impl Destruct for m::W {\n fn drop_glue(&mut self) { %s }\n}\n'%cl
def t(n,gl,cl,claim,dec=D,src=G): r(n,dec+src,['g'],gl+'fn m::g(b: Box<u32>, v: Vec<u32>) { %s }\n'%cl,claim)
gB='owns self.b; consumes Box<u32>(self.b);'
gV='owns self.b; owns self.v; consumes Box<u32>(self.b); consumes Vec<u32>(self.v);'
gX='owns self.b; owns self.v; consumes Box<u32>(self.b); owns Vec<u32>(self.v);'
t('n_F','','consumes Box<u32>(b); owns Vec<u32>(v); ensures 0 == 0;','FALSE')
t('n_T','','consumes Box<u32>(b); consumes Vec<u32>(v); ensures 0 == 0;','true')
t('gB_F',glue(gB),'consumes Box<u32>(b); owns Vec<u32>(v); ensures 0 == 0;','FALSE')
t('gB_T',glue(gB),'consumes Box<u32>(b); consumes Vec<u32>(v); ensures 0 == 0;','glue omits v: FALSE glue')
t('gV_F',glue(gV),'consumes Box<u32>(b); owns Vec<u32>(v); ensures 0 == 0;','FALSE')
t('gV_T',glue(gV),'consumes Box<u32>(b); consumes Vec<u32>(v); ensures 0 == 0;','true')
t('gX_F',glue(gX),'consumes Box<u32>(b); owns Vec<u32>(v); ensures 0 == 0;','FALSE')
P="pub fn g(w: W) {}"
def q(n,gl,cl,claim): r(n,D+P,['g'],gl+'fn m::g(w: m::W) { %s }\n'%cl,claim)
q('p_F',glue(gB),'consumes Box<u32>(w.b); owns Vec<u32>(w.v); ensures 0 == 0;','FALSE')
q('p_T',glue(gV),'consumes Box<u32>(w.b); consumes Vec<u32>(w.v); ensures 0 == 0;','true')
q('p_D',glue(gV),'consumes Box<u32>(w.b); ensures 0 == 0;','?')
