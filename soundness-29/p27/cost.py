import subprocess,os,re
S=os.environ['S']
def prog(nv,nf,st):
    ps=', '.join(f'struct bx *b{i}' for i in range(nv))+''.join(f', int *p{i}' for i in range(nf))+', int *g'
    ks=', '.join(f'struct bx* b{i}' for i in range(nv))+''.join(f', int32* p{i}' for i in range(nf))+', int32* g'
    c='#include <stdlib.h>\nstruct bx { int *p; int *q; };\nint h(%s) { %s%sreturn 0; }\n'%(ps,''.join(f'free(p{i}); ' for i in range(nf)),'*g = 1; '*st)
    k='int32 h(%s) { %s%sowns g[0..1]; ensures result == 0; }'%(ks,''.join(f'views b{i}->p; ' for i in range(nv)),''.join(f'consumes p{i}[0..1]; consumes allocation(p{i}, 4); ' for i in range(nf)))
    return '# x\n```c filename=t.c\n%s```\n```click\nverifying "t.c";\n%s\n```\n```expect\npass\n```\n'%(c,k)
for nv,nf,st in ((1,1,0),(4,1,0),(8,1,0),(1,4,0),(1,8,0),(4,4,4),(8,8,8)):
    f='n/cost.md'; open(f,'w').write(prog(nv,nf,st)); o=[]
    for b in ('rel363','370v'):
        p=subprocess.run([S+'/bin/click-'+b,'profile',f],capture_output=True,text=True); z=p.stdout+p.stderr; m=re.findall(r'([\d,]+)\s*(?:work )?units',z); o.append((p.returncode,m[:3]))
    print(nv,nf,st,*o)
print(z[:900])
