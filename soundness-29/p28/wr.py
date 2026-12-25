import subprocess,os,sys
S=os.environ['S']; bs=sys.argv[1].split(',')
def run(n,c,k):
    f='n/%s.md'%n; open(f,'w').write('# x\n```c filename=t.c\n#include <stdlib.h>\n%s\n```\n```click\nverifying "t.c";\n%s\n```\n```expect\npass\n```\n'%(c,k)); o=[]
    for b in bs:
        p=subprocess.run([S+'/bin/click-'+b,'verify',f],capture_output=True,text=True); z=' '.join((p.stdout+p.stderr).split()); o.append('ok' if p.returncode==0 else 'freed' if 'into a freed' in z else 'REF')
    print('%-14s'%n,*o,z[:170] if o[-1]=='REF' else '',flush=True)
CT={'i32':('int','int32'),'i64':('long','int64'),'u32':('unsigned','uint32'),'u64':('unsigned long','uint64')}
for t,(c,k) in CT.items():
    for n,rq in (('eq3','n == 3'),('ge3','n >= 3'),('ge4','n >= 4'),('eq4','n == 4'),('neg','n < 0')):
        if t[0]=='u' and n=='neg': continue
        rr={'eq3':'','ge3':' requires n < 9;','ge4':' requires n < 9;','eq4':'','neg':' requires 0 - 9 < n;'}[n]
        run(f'{t}_{n}',f'int f(int *p, int *r, {c} n) {{ free(p); return r == 0; }}',f'int32 f(int32* p, int32* r, {k} n) {{ requires r == p + n; requires {rq};{rr} consumes p[0..3]; consumes allocation(p, 12); views r[0..1]; ensures 0 <= result; }}')
H='int32 f(int32* p, int32* r, int32 n) { requires r == p + n; %s consumes p[0..3]; consumes allocation(p, 12); views r[0..1]; ensures 0 <= result; }'
C='int f(int *p, int *r, int n) { free(p); return r == 0; }'
run('have3',C,H%'requires n == 3;'+' by { have r == p + 3 by close(); step_until(function.exit); close(); }')
run('req_both',C,H%'requires n == 3; requires r == p + 3;')
run('req_const',C.replace(', int n',''),H.replace('p + n','p + 3').replace(', int32 n','')%'')
run('have4',C,H%'requires n == 4;'+' by { have r == p + 4 by close(); step_until(function.exit); close(); }')
run('separate',C,H%'requires n >= 3; requires separate(memory(r[0..1]), memory(p[0..3]));')
run('allocn',C,'int32 f(int32* p, int32* r, int32 n) { requires r == p + n; requires 0 < n and n < 100; consumes p[0..n]; consumes allocation(p, n * 4); views r[0..1]; ensures 0 <= result; }')
run('in_eq1',C,H.replace(' views r[0..1];','')%'requires n == 1;')
