import subprocess,os
S=os.environ['S']
def T(u,k): return 'int *q = malloc(12); if (q == 0) { return 7; } int *z = q%s; int *t = %s; if (%s == z) { t = z; } *z = 1; if (%s == z) { *t = 7; } else { *z = 7; } int x = *z; free(q); return x;'%(' + %d'%k if k else '',u,u,u)
I='int *id(int *x) { return x; }\n'; K='int32* id(int32* x) { ensures result == x; }\n'
s='int *p, int *r'; ks='int32* p, int32* r'
for n,b,rq,off,sg,kk,extra in (
 ('copy','free(p); int *u = p; '+T('u',0),'',0,s,ks,''),
 ('copyr','free(p); int *u = r; '+T('u',1),'requires r == p + 1;',1,s,ks,''),
 ('copyeq','free(p); int *u = r; '+T('u',0),'requires r == p;',0,s,ks,''),
 ('rm1','free(p); '+T('r',1),'requires r - 1 == p;',1,s,ks,''),
 ('any','free(p); '+T('r',1),'requires any (k: int32) => 0 <= k and k < 3 and r == p + k;',1,s,ks,''),
 ('any2','free(p); '+T('r',1),'requires exists (k: int32) { 0 <= k and k < 3 and r == p + k };',1,s,ks,''),
 ('idp1','int *u = id(p); u = u + 1; free(p); '+T('u',1),'',1,s,ks,'')):
    N=9; b=b.replace('malloc(12)','malloc(36)')
    c='#include <stdlib.h>\n'+I+'int f(%s) { %s }\n'%(sg,b)
    f='n/w_%s.md'%n; open(f,'w').write('# x\n```c filename=t.c\n%s```\n```click\nverifying "t.c";\n%sint32 f(%s) { %s consumes p[0..9]; consumes allocation(p, 36); ensures result == 7; }\n```\n```expect\npass\n```\n'%(c,K,kk,rq))
    v=[]
    for bb in ('m0395','363m'):
        p=subprocess.run([S+'/bin/click-'+bb,'verify',f],capture_output=True,text=True); z=' '.join((p.stdout+p.stderr).split()); v.append('ACC' if p.returncode==0 else 'freed' if 'into a freed' in z else 'REF '+z[:120])
    open('g/y.c','w').write('#include <stdio.h>\n'+c.replace('\nint f(','\n__attribute__((noipa)) int f(')+'int main(void) { int *p = malloc(36); for (int i = 0; i < 9; i++) p[i] = 5; printf("%%d", f(p, p + %d%s)); }\n'%(off,extra))
    o=[subprocess.run(f'{cc} -w {op} g/y.c -o g/y && ./g/y',shell=True,capture_output=True,text=True).stdout for cc in('gcc','clang') for op in('-O0','-O1','-O2','-O3')]
    print('%-7s gcc %s clang %s'%(n,' '.join(o[:4]),' '.join(o[4:])),*v,flush=True)
