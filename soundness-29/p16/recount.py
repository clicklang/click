import g,g2,re,sys,os
from concurrent.futures import ThreadPoolExecutor
def chk(a):
    m,s=a
    if m is g:
        o=g.native(s)[3]; return a,o
    return a,g2.one(s)
j=[]
for f,m in (('r.g2',g),('r.g',g),('r.m',g2),('r.m2',g2)):
    for l in open(f):
        x=l.split('\t')
        if len(x)>1 and x[1].startswith('UB') and x[0].isdigit(): j.append((m,int(x[0])))
j=list({(m.__name__,s):(m,s) for m,s in j}.values()); print(len(j),flush=True); n=0
with ThreadPoolExecutor(3) as ex:
    for (m,s),o in ex.map(chk,j):
        if m is g and o[0]=='UB' or m is g2 and o[1].startswith('UB'): continue
        n+=1; r=g.one(s) if m is g else o; print(m.__name__,s,r[1],r[2][:330].replace('\n',' '),'|',r[3][:200].replace('\n',' '),flush=True)
print('only clang:',n)
