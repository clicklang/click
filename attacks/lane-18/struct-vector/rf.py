import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
for tn,R,mk in (('err','Result<u32, Vec<u32>>','Err(v)'),('ok','Result<Vec<u32>, u32>','Ok(v)')):
    D="pub struct W { v: %s }\npub fn g(v: Vec<u32>) { let w = W { v: %s }; }"%(R,mk)
    f=' by { fold(%s(%s::%s)); }'%(R,R,mk)
    r(tn+'_none',D,['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); }\n','true, no fold')
    r(tn+'_fold',D,['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); }'+f+'\n','true, fold')
    r(tn+'_F',D,['g'],'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); }'+f+'\n','FALSE')
