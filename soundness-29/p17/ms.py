import subprocess,re,os
from concurrent.futures import ThreadPoolExecutor
import t
H='''
#include <stdio.h>
#include <string.h>
#define P(d,n) memset(d,G,n)
static void show(void*p,int n){for(int i=0;i<n;i++)printf("%02x",((unsigned char*)p)[i]);}
'''
DEF={'in3':'void in3(int *d){d[0]=d[1]=d[2]=5;}','ul':'void ul(long *d){P(d,8);}','uc':'void uc(int *d){P(d,4);}','ini':'void ini(int *d){*d=5;}','ucc':'void ucc(unsigned char *d){P(d,1);}','ucv':'void ucv(struct V *d){P(d,sizeof *d);}','ucp':'void ucp(struct P *d){P(d,sizeof *d);}','uc3':'void uc3(int *d){P(d,12);}','uc2':'void uc2(int *d){P(d,8);}','ucn':'void ucn(int *d,int n){P(d,4*n);}','rv':'void rv(int *d,const int *s){*d=*s;}','in2':'void in2(int *d){*d=5;}','ucc4':'void ucc4(unsigned char *d){P(d,4);}','ur':'void ur(int *d){P(d,4);}'}
# Does the borrowed object come back with every caller-written byte readable? top's object is checked whole.
def go(c):
    n,s,k=c
    body='\n'.join(v for f,v in DEF.items() if re.search(r'\bvoid '+f+r'\(',s))
    m=re.search(r'int top\(void\) \{(.*)\}\n',s); tb=m.group(1); L=re.search(r'\blo\(([^;]*)\);',tb)
    if not L: return n,'nolo',''
    a=L.group(1).split(',')[0].strip(); a=a if a else '&s'
    if a.startswith('&'): e=a[1:]; ck=f'show(&{e}, sizeof {e})'
    else: e=a; ck=f'show({e}, sizeof {e})'
    if 'struct B b' in tb: ck='show(&x, sizeof x)'
    pad='struct P v' in tb
    if pad: ck='show(&v.c,1); show(&v.n,4)'
    tb2=tb[:L.end()]+f' {ck}; return 0; '
    src=H+s[:m.start(1)]+tb2+'}\n'+body+'\nint main(void){return top();}\n'
    f=f'msan/{n}.c'; open(f,'w').write(src)
    o=[]
    for g,m2 in ((0xAA,'pattern'),(0x55,'zero')):
        x=f'msan/{n}.{g}'
        r=subprocess.run(['clang','-w','-O0',f'-DG={g}',f'-ftrivial-auto-var-init={m2}',f,'-o',x],capture_output=True,text=True)
        if r.returncode: return n,'nocc',r.stderr[:200]
        r=subprocess.run([x],capture_output=True,text=True,timeout=20); o.append((r.returncode,r.stdout))
        os.remove(x)
    return n,('bad' if o[0][0] or not o[0][1] else 'kept' if o[0]==o[1] else 'lost'),str(o)
with ThreadPoolExecutor(4) as ex:
    for n,v,e in ex.map(go,t.C):
        kind=re.sub(r'^(R|V)\d','',n)[0]
        bad=(kind=='F' and v=='kept') or (kind in'TL' and v!='kept') or v in('nocc','nolo','bad')
        print(n,v,'<<<' if bad else '',e.replace('\n',' ') if bad else '')
