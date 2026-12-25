import os,shutil
d='g5'; shutil.rmtree(d,ignore_errors=True); os.mkdir(d)
V='struct vec { int *data; int len; int cap; };\n'; N='struct node { int value; struct node *next; };\n'
F="fact 0 <= p->len; fact p->len <= p->cap; fact 1 <= p->cap; fact p->cap <= 1000; "
R={
'fixed':('resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }\n',0),
'fixedf':('resource R(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }\n',1),
'splitf':('resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }\n',1),
'vecf':('resource R(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..p->cap]; fact p->cap == cap; '+F+'}\n',1),
}
SL='resource R(p: struct node*) { if p != 0 { owns *p; owns R(p->next); } }\n'
CALLS={
'touch':('void touch(int *x) { *x = 5; }\n','void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }\n'),
'setlen':('void setlen(struct vec *v) { v->len = 0; }\n','void setlen(struct vec* v) { owns v->len; ensures v->len == 0; } by { step_until(function.exit); close(); }\n'),
'peek':('int peek(int *x) { return *x; }\n','int32 peek(int32* x) { views *x; } by { step_until(function.exit); close(); }\n'),
'setdata':('void setdata(struct vec *v, int *x) { v->data = x; }\n','void setdata(struct vec* v, int32* x) { owns v->data; ensures v->data == x; } by { step_until(function.exit); close(); }\n'),
}
X='step_until(function.exit);\nclose();\n'; S1='step();\n'
def out(f,decl,body,ct,pr,calls=(),two=False,ty='struct vec'):
    st=V if ty=='struct vec' else N
    p1=f'{ty} *n'+(f', {ty} *m' if two else '')+', int *q, int *z, int k, int *w, int *d'; p2=f'{ty}* n'+(f', {ty}* m' if two else '')+', int32* q, int32* z, int32 k, int32* w, int32* d'
    open(f'{d}/{f}.c','w').write(st+''.join(CALLS[c][0] for c in calls)+f'void f({p1}) {{\n    {body}\n}}\n')
    open(f'{d}/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{decl}{"".join(CALLS[c][1] for c in calls)}void f({p2}) {{\n{ct}}} by {{\n{pr}}}\n')
def claims(r):
    z=lambda e:f'separate({e}, memory(*z))'
    yield 'z',f'requires {z(r)};\nensures {z(r)};\n'
    yield 'contains',f'requires contains({r}, memory(*z));\nensures contains({r}, memory(*z));\n'
    yield 'named',f'ensures separate(memory(*q), at(function.entry, {r}));\n'
def trio(name,decl,r,body,base,pr,calls=(),true=True,two=False,ty='struct vec',only=None):
    """true: every claim must verify. false: z claim must be refused, `ok` must verify."""
    if true:
        for c,t in claims(r):
            if not only or c in only: out(f'{name}__{c}',decl,body,base+t,pr,calls,two,ty)
    else:
        z=f'separate({r}, memory(*z))'
        out(f'{name}__FALSE',decl,body,base+f'requires {z};\nensures {z};\n',pr,calls,two,ty)
        out(f'{name}__ok',decl,body,base,pr,calls,two,ty)
def opens(r): return {'unfold':lambda b:f'unfold({r});\n{b}fold({r});\n','with':lambda b:f'with ({r}) {{\n{b}}}\n'}
SW='requires n->data == d;\nconsumes w[0..4];\nproduces d[0..4];\n'   # trade the buffer for w
for n,(decl,inst) in R.items():
    r='l' if inst else 'R(n)'; own=('l: ' if inst else '')+'R(n)'; base=f'owns {own};\nowns *q;\n'; f4=n!='vecf'
    r2='l2' if inst else 'R(m)'; own2=('l2: ' if inst else '')+'R(m)'
    for on,o in opens(r).items():
        # early return
        trio(f'{n}__{on}_early',decl,r,'if (k) { n->len = 0; return; } *q = 2; n->data[0] = 3;',base,f'if k != 0 {{\nstep();\n{o(S1)}{X}}} else {{\nstep();\nstep();\n{o(S1*2)}{X}}}\n')
        trio(f'{n}__{on}_early_late',decl,r,'*q = 1; if (k) { return; } n->data[0] = 3; *q = 4;',base,o(S1)+f'if k != 0 {{\n{X}}} else {{\nstep();\nstep();\n{o(S1)}{X}}}\n')
        # calls while open
        for cn,b,cs in (('touch','touch(q);',('touch',)),('elem','touch(n->data);',('touch',)),('setlen','setlen(n);',('setlen',)),('peek','peek(n->data); *q = 1;',('peek',)),('two','touch(q); setlen(n); touch(q);',('touch','setlen'))):
            trio(f'{n}__{on}_call{cn}',decl,r,b,base,o(S1*b.count(';'))+X,cs)
        # a loop inside one opening
        inner='invariant 0 <= i;\ninvariant i <= 3;\ndecreases 3 - i;\nowns *q;\n'
        if on=='unfold': trio(f'{n}__{on}_loopinside',decl,r,'int i = 0; while (i < 3) { *q = i; i = i + 1; }',base,o('step_until(loop(0).entry);\nloop {\n'+inner+'}\n')+X)
        # nested loops, opened in the inner body
        z=f'separate({r}, memory(*z))'
        for iv,cl in (('inv',f'requires {z};\nensures {z};\n'),('ok','')):
            I=f'invariant {z};\n' if iv=='inv' else ''
            body='int i = 0; while (i < 3) { int j = 0; while (j < 2) { n->data[j] = i; j = j + 1; } *q = i; i = i + 1; }'
            pr=f'step_until(loop(0).entry);\nloop {{\ninvariant 0 <= i;\ninvariant i <= 3;\n{I}decreases 3 - i;\nowns *q;\nowns {own};\nmaintain by {{\nstep();\nstep();\nloop {{\ninvariant 0 <= j;\ninvariant j <= 2;\ninvariant 0 <= i;\ninvariant i < 3;\n{I}decreases 2 - j;\nowns {own};\nmaintain by {{ {o(S1)}step();\nclose(); }}\n}}\nstep();\nstep();\nclose();\n}}\n}}\n'+X
            if f4: out(f'{n}__{on}_nestedloops__{iv}',decl,body,base+cl,pr)
        # FALSE twins: somewhere on the way the buffer is traded
        if f4:
            trio(f'{n}__{on}_early_swap',decl,r,'if (k) { *q = 1; return; } *q = 2; n->data = w;',base+'requires k == 0;\n'+SW,f'if k != 0 {{\nclose();\n}} else {{\nstep();\nstep();\n{o(S1*2)}{X}}}\n',true=False)
            trio(f'{n}__{on}_call_swap',decl,r,'touch(q); setdata(n, w); touch(q);',base+SW,o(S1*3)+X,('touch','setdata'),true=False)
            if on=='unfold': trio(f'{n}__{on}_loop_then_swap',decl,r,'int i = 0; while (i < 3) { *q = i; i = i + 1; } n->data = w;',base+SW,o('step_until(loop(0).entry);\nloop {\n'+inner+'}\nstep();\n')+X,true=False)
    # two resources open at once
    b2=f'owns {own};\nowns {own2};\nowns *q;\n'; z1=f'separate({r}, memory(*z))'; z2=f'separate({r2}, memory(*z))'; ss=f'separate({r}, {r2})'
    both=lambda s:f'unfold({r});\nunfold({r2});\n{s}fold({r2});\nfold({r});\n'; cross=lambda s:f'unfold({r});\nunfold({r2});\n{s}fold({r});\nfold({r2});\n'
    nest=lambda s:f'with ({r}) {{\nwith ({r2}) {{\n{s}}}\n}}\n'
    for on,o in {'both':both,'cross':cross,'nest':nest}.items():
        for bn,(b,k) in {'q':('*q = 1;',1),'copy':('n->data[0] = m->data[0]; m->data[1] = 7;',2),'len':('n->len = 0; *q = 1; m->len = 0;',3)}.items():
            for cn,rq,en in (('z',f'requires {z1};\nrequires {z2};\n',f'ensures {z1};\nensures {z2};\n'),('one',f'requires {z2};\n',f'ensures {z2};\n'),('pair','',f'ensures {ss};\n'),('named','',f'ensures separate(at(function.entry, {r}), at(function.entry, {r2}));\n')):
                out(f'{n}__{on}_{bn}__{cn}',decl,b,b2+rq+en,o(S1*k)+X,(),True)
        if f4: # the two trade buffers: a claim about one no longer holds, about both it does
            b='n->data = w; m->data = d;'; b3=b2+'requires n->data == d;\nrequires m->data == w;\n'
            out(f'{n}__{on}_trade__FALSE',decl,b,b3+f'requires {z1};\nensures {z1};\n',o(S1*2)+X,(),True)
            out(f'{n}__{on}_trade__ok',decl,b,b3,o(S1*2)+X,(),True)
# swap-remove; extent read from cap, then from len
CAP='resource R(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; '+F+'}\n'
LEN='resource R(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->len]; fact p->len == len; fact 0 <= p->len; fact p->len <= 1000; }\n'
body='n->data[k] = n->data[n->len - 1]; n->len = n->len - 1; *q = k;'
for n,decl,extra in (('cap',CAP,''),('len',LEN,'')):
    ct=f'consumes l: R(n);\nowns *q;\nrequires 0 <= k;\nrequires k < n->len;\nproduces t: R(n);\n{extra}'
    pr='unfold(l);\nstep();\nstep();\nlet t = fold(R(n), { len: l.len - 1 });\n'+X
    out(f'swapremove_{n}__ok',decl,body,ct,pr)
    out(f'swapremove_{n}__z',decl,body,ct+'requires separate(l, memory(*z));\nensures separate(t, memory(*z));\n',pr)
    out(f'swapremove_{n}__q',decl,body,ct+'ensures separate(t, memory(*q));\n',pr)
    out(f'swapremove_{n}__named',decl,body,ct+'ensures separate(memory(*q), at(function.entry, l));\n',pr)
    out(f'swapremove_{n}__{"contains" if n=="cap" else "containsFALSE"}',decl,body,ct+'requires contains(l, memory(*z));\nensures contains(t, memory(*z));\n',pr)
