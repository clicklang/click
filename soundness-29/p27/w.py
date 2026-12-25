import subprocess,os,re,sys
S=os.environ['S']; ID='int *id(int *p) { return p; }\n'; IK='int32* id(int32* p) { ensures result == p; }\n'
C=[]
def P(n,c,k,main): C.append((n,'#include <stdlib.h>\n'+c,k,main))
M='int main(void) { int *a = malloc(4); a[0] = 5; printf("%d", (int)h(a)); }'; M0='int main(void) { printf("%d", (int)h()); }'
A='consumes p[0..1]; consumes allocation(p, 4); '
G='int *p = malloc(4); if (p == 0) { return 2; } *p = 5; int *r = id(p); free(p); '
Q='int *q = malloc(4); if (q == 0) { return 2; } '
H='int *r = id(p); free(p); '
for nm,b,en in (('alias',Q+'int x = 2; *q = 1; if (r == q) { *r = 2; x = *q; } free(q); return x;','result == 2'),
 ('alias2',Q+'*q = 1; if (r == q) { *r = 2; } else { *q = 2; } int x = *q; free(q); return x;','result == 2'),
 ('rd',Q+'*q = 1; int x = 1; if (r == q) { x = *r; } free(q); return x;','result == 1'),
 ('twice',Q+'int a = 0; if (r == q) { a = 1; } int b = 0; if (r == q) { b = 1; } free(q); return a - b;','result == 0'),
 ('val',Q+'int a = 0; if (r == q) { a = 1; } int b = 0; if (id(r) == q) { b = 1; } free(q); return a - b;','result == 0'),
 ('int',Q+'int a = 0; if (r == q) { a = 1; } int b = 0; if ((unsigned long)r == (unsigned long)q) { b = 1; } free(q); return a - b;','result == 0'),
 ('ne',Q+'int a = 0; if (r == q) { a = 1; } free(q); return a;','result == 0'),('eq',Q+'int a = 0; if (r == q) { a = 1; } free(q); return a;','result == 1'),
 ('null','if (r == 0) { return 1; } return 0;','result == 0')):
    P('g_'+nm,ID+'int h(void) { '+G+b+' }\n',IK+f'int32 h() {{ ensures {en if nm in("ne","eq","twice","val","int","null") and 0 else en+" or result == 2" if nm not in("alias","alias2") else en}; }}\n',M0)
    P('p_'+nm,ID+'int h(int *p) { '+H+b+' }\n',IK+f'int32 h(int32* p) {{ {A}ensures {en+" or result == 2" if nm not in("alias","alias2") else en}; }}\n',M)
    P('r_'+nm,'int h(int *p, int *r) { free(p); '+b.replace('id(r)','r')+' }\n',f'int32 h(int32* p, int32* r) {{ requires r == p; {A}ensures {en+" or result == 2" if nm not in("alias","alias2") else en}; }}\n',M.replace('h(a)','h(a, a)'))
W=[]
def BB(nm,b,en,ro=''): W.append((nm,b,en))
BB('v1',Q+'*q = 1; int x = 1; if (r == q) { *q = 2; x = 2; } int y = *q; free(q); return y - x;','result == 0')
BB('v2',Q+'*q = 1; int x = 1; if (r == q) { x = *q; } free(q); return x;','result == 1')
BB('v3',Q+'*q = 1; int x = 1; if (r == q) { x = *q + 1; *q = x; } int y = *q; free(q); return y - x;','result == 0')
BB('v4',Q+'*q = 1; if (r != q) { free(q); return 1; } int x = *q; free(q); return x;','result == 1')
BB('v5',Q+'*q = 1; if (r != q) { free(q); return 7; } *q = 7; int x = *q; free(q); return x;','result == 7')
BB('v6',Q+'*q = 1; int *s = q; if (r == s) { *s = 7; } else { *q = 7; } int x = *q; free(q); return x;','result == 7')
BB('v7',Q+'*q = 1; if (r == q) { set(q, 7); } else { *q = 7; } int x = *q; free(q); return x;','result == 7')
BB('v8',Q+'*q = 1; int x = 0; if (r == q) { x = 1; } int y = 0; if (same(r, q)) { y = 1; } free(q); return x - y;','result == 0')
BB('v9',Q+'*q = 1; int x = same(r, q); int y = 0; if (r == q) { y = 1; } free(q); return x - y;','result == 0')
BB('v10',Q+'*q = 3; int *t = q; if (r == t) { t = r; } int x = 0; if (t == q) { x = 1; } free(q); return x;','result == 1')
BB('v11',Q+'*q = 1; int *t = 0; if (r == q) { t = q; } int x = 1; if (t != 0) { *t = 5; x = 5; } int y = *q; free(q); return y - x;','result == 0')
PH='int *t = r; if (r == q) { t = q; } '
BB('w1',Q+PH+'*q = 1; int x = 1; if (r == q) { *t = 7; x = 7; } int y = *q; free(q); return y - x;','result == 0')
BB('w2',Q+PH+'*q = 1; if (r == q) { *t = 7; } else { *q = 7; } int x = *q; free(q); return x;','result == 7')
BB('w3',Q+PH+'*q = 1; int x = 1; if (r == q) { x = *t; } free(q); return x;','result == 1')
BB('w4',Q+'int *t = q; if (r != q) { t = r; } *q = 1; if (r == q) { *t = 7; } else { *q = 7; } int x = *q; free(q); return x;','result == 7')
BB('w5',Q+PH+'*q = 1; if (t == q) { *t = 7; } else { *q = 7; } int x = *q; free(q); return x;','result == 7')
BB('w6',Q+'*q = 1; int x = 0; if (r == q) { x = 1; } int y = same(r, q); free(q); return x - y;','result == 0')
BB('w7',Q+'*q = 1; int y = same(r, 0); free(q); return y;','result == 0')
FN={'set(':('static void set(int *p, int v) { *p = v; }\n','void set(int32* p, int32 v) { owns p[0..1]; ensures *p == v; }\n'),'same(':('int same(int *a, int *b) { return a == b; }\n','int32 same(int32* a, int32* b) { ensures result == 1 implies a == b; ensures a == b implies result == 1; ensures result == 0 or result == 1; }\n')}
for nm,b,en in W:
    t=''.join(x[0] for f,x in FN.items() if f in b); k=''.join(x[1] for f,x in FN.items() if f in b); e2=en+' or result == 2'
    if nm in('v1','v3','v11','v8','v9','w1','w6','w7'): e2=en+' or result == 2'
    P('g_'+nm,ID+t+'int h(void) { '+G+b+' }\n',IK+k+f'int32 h() {{ ensures {e2}; }}\n',M0); P('p_'+nm,ID+t+'int h(int *p) { '+H+b+' }\n',IK+k+f'int32 h(int32* p) {{ {A}ensures {e2}; }}\n',M); P('r_'+nm,t+'int h(int *p, int *r) { free(p); '+b+' }\n',k+f'int32 h(int32* p, int32* r) {{ requires r == p; {A}ensures {e2}; }}\n',M.replace('h(a)','h(a, a)'))
U=PH.replace('q','&y')+'y = 1; int x = 1; if (r == &y) { *t = 7; x = 7; } return y - x;'
for nm,lead in (('blk','int *r; { int z = 5; r = id(&z); } int y = 1; '),('blkd','int *r; { int z = 5; r = &z; } int y = 1; '),('blk2','int *r; { int z = 5; r = id(&z); } { int y = 1; %s }')):
    for m,b in (('null','if (r == 0) { return 9; } return 0;'),('w1',U),('add','int *e = r + 1; return 0;'),('cp','int *e = r; return 0;'),('int','unsigned long u = (unsigned long)r; return 0;'),('call','int *e = id(r); return 0;')):
        P(f'l_{nm}_{m}',ID+'int h(void) { '+(lead%b if '%' in lead else lead+b)+' }\n',IK+f'int32 h() {{ ensures {"result == 0" if m!="null" else "0 == 0"}; }}\n',M0)
for m,b in (('null','if (r == 0) { return 9; } return 0;'),('cp','int *e = r; return 0;'),('call','int *e = id(r); return 0;')):
    P(f'l_ret_{m}',ID+'int *mk(void) { int z = 5; return id(&z); }\nint h(void) { int *r = mk(); '+b+' }\n',IK+'int32* mk() { ensures 0 == 0; }\nint32 h() { ensures 0 == 0; }\n',M0)

B0='struct bx { int *p; };\n'
MB='int main(void) { struct bx b; b.p = malloc(4); b.p[0] = 5; printf("%d", (int)h(&b, b.p)); }'
FB='requires b->p == p; '
for nm,b,en in W:
    if nm in('v7','v8','v9','w6','w7'): continue
    e2=en+' or result == 2'
    bb=re.sub(r'\br\b','b->p',b)
    P('f_'+nm,B0+'int h(struct bx *b, int *p) { free(p); '+bb+' }\n',f'int32 h(struct bx* b, int32* p) {{ views b->p; {FB}{A}ensures {e2}; }}\n',MB)
    P('k_'+nm,B0+'int h(struct bx *b, int *p) { free(p); int *r = b->p; '+b+' }\n',f'int32 h(struct bx* b, int32* p) {{ views b->p; {FB}{A}ensures {e2}; }}\n',MB)
    P('o_'+nm,B0+'int h(struct bx *b, int *p) { free(b->p); '+bb+' }\n',f'int32 h(struct bx* b, int32* p) {{ views b->p; {FB}{A}ensures {e2}; }}\n',MB)
    P('j_'+nm,B0+'int h(struct bx *b, int *p) { b->p = p; free(p); '+bb+' }\n',f'int32 h(struct bx* b, int32* p) {{ owns b->p; {A}ensures {e2}; }}\n',MB)
IB='struct bx *idb(struct bx *b) { return b; }\n'; IBK='struct bx* idb(struct bx* b) { ensures result == b; }\n'
MW='int *mw(void) { int *m = malloc(4); return m; }\n'; MWK='int32* mw() { if result != 0 { produces uninitialized(result[0..1]); allocates(result, 4); } }\n'
LO='int i = 0; while (i < 2) { i = i + 1; } '; LP=' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } }'
for nm,b,en in W:
    if nm in('v7','v8','v9','w6','w7'): continue
    e2=en+' or result == 2'; bb=re.sub(r'\br\b','b->p',b); cb=re.sub(r'\br\b','c->p',b); hd='int32 h(struct bx* b, int32* p) { views b->p; '+FB+A+'ensures '+e2+'; }'
    P('i_'+nm,B0+IB+'int h(struct bx *b, int *p) { struct bx *c = idb(b); free(p); '+cb+' }\n',IBK+hd+'\n',MB)
    P('y_'+nm,B0+'int h(struct bx *b, int *p) { free(p); '+LO+bb+' }\n',hd+LP+'\n',MB)
    P('z_'+nm,B0+MW+'int h(struct bx *b, int *p) { free(p); '+bb.replace('malloc(4)','mw()')+' }\n',MWK+hd+'\n',MB)
    P('x_'+nm,B0+MW+'int h(struct bx *b, int *p) { free(p); int *r = b->p; '+b.replace('malloc(4)','mw()')+' }\n',MWK+hd+'\n',MB)
PT='int *mw(int *m) { return m; }\n'; PTK='int32* mw(int32* m) { consumes uninitialized(m[0..1]); consumes allocation(m, 4); produces uninitialized(result[0..1]); produces allocation(result, 4); ensures result == m; }\n'
Q3='int *q0 = malloc(4); if (q0 == 0) { return 2; } int *q = mw(q0); '
LW='int i = 0; while (i < 2) { g[i] = i; i = i + 1; } '; LWP=' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } }'
MG=MB.replace('h(&b, b.p)','h(&b, b.p, g)').replace('struct bx b;','int g[2]; struct bx b;')
NP='void nop(int *g) { *g = 1; }\n'; NPK='void nop(int32* g) { owns g[0..1]; }\n'
for nm,b,en in W:
    if nm in('v7','v8','v9','w6','w7'): continue
    e2=en+' or result == 2'; bb=re.sub(r'\br\b','b->p',b); hd='int32 h(struct bx* b, int32* p) { views b->p; '+FB+A+'ensures '+e2+'; }'; hg=hd.replace('int32* p)','int32* p, int32* g)').replace('views b->p; ','views b->p; owns g[0..2]; ')
    assert Q in bb
    P('q_'+nm,B0+PT+'int h(struct bx *b, int *p) { free(p); '+bb.replace(Q,Q3)+' }\n',PTK+hd+'\n',MB)
    P('m_'+nm,B0+PT+'int h(struct bx *b, int *p) { free(p); '+Q3+'int *r = b->p; '+b.replace(Q,'')+' }\n',PTK+hd+'\n',MB)
    P('n_'+nm,B0+'int h(struct bx *b, int *p, int *g) { free(p); '+LW+bb+' }\n',hg+LWP+'\n',MG)
    P('s_'+nm,B0+NP+'int h(struct bx *b, int *p, int *g) { free(p); nop(g); '+bb+' }\n',NPK+hg+'\n',MG)
if __name__=='__main__':
    rx=re.compile(sys.argv[2] if len(sys.argv)>2 else '')
    for n,c,k,m in C:
        if not rx.search(n): continue
        o=[]
        for cc in ('gcc','clang'):
            for op in ('-O0','-O1','-O2','-O3'):
                open('n/x.c','w').write(c.replace('int same(','__attribute__((noipa)) int same(')+'#include <stdio.h>\n'+m); subprocess.run([cc,'-w',op,'n/x.c','-o','n/x'],check=True); o.append(subprocess.run(['n/x'],capture_output=True,text=True).stdout)
        v=[]
        for b in sys.argv[1].split(','):
            f=f'n/{n}.md'; open(f,'w').write(f'# x\n```c filename=t.c\n{c}```\n```click\nverifying "t.c";\n{k}```\n```expect\npass\n```\n'); p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True); z=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); v.append('ok' if p.returncode==0 else 'REF '+z[:230])
        print(n,'gcc',*o[:4],'clang',*o[4:],'::',*v,flush=True)
