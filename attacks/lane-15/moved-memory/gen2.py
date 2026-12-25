import itertools,os,sys
out=sys.argv[1]; os.makedirs(out,exist_ok=True); idx=open(out+'/index.tsv','w'); n=0
def emit(name,c,k,exp):
    global n
    open(f"{out}/{name}.md",'w').write(f"# t\n\n```c filename=t.c\n{c}```\n\n```click\nverifying \"t.c\" as file;\n{k}```\n\n```expect\npass\n```\n"); idx.write(f"{name}\t{int(exp)}\n"); n+=1
PL={'glob':('int s;\n','','','owns file::s;','s','&s','&file::s',''),
 'ptr':('',', int *g0',', int32* g0','owns *g0;','*g0','g0','g0',''),
 'field':('struct two { int m; int n; };\n',', struct two *t',', struct two* t','owns *t;','t->n','&t->n','&t->n',''),
 'arr':('',', int *a',', int32* a','owns a[0..4];','a[2]','&a[2]','&a[2]',''),
 'loc':('','','','','y','&y','&y','    int y;\n')}
RT={'none':('void','void','',''),'rec':('struct slot','struct slot','ensures 0 == 0;',''),'alloc':('int *','int32*','allocates(result, 4); produces *result; ensures result != 0;','free(w);'),
 'recres':('struct slot','struct slot','ensures result.p == g;','')}
# B1: the cell itself is moved away and handed back, with something in between
OUTS={'moves_out box(g);':1,'produces box(g);':0,'produces box(g); ensures *g == 11;':0,'produces *g;':0}
for (p,P),(r,R),mi,(oi,(mo,keep)),mid in itertools.product(PL.items(),RT.items(),('moves_in','consumes'),enumerate(OUTS.items()),('nothing','mut','other','mutrec')):
    if r=='recres': mo=mo.replace('box(g)','box(result.p)')
    if '*g ==' in mo: continue
    raw='produces *g' in mo
    for val in (10,11):
        dcl={'none':'','alloc':'    int *w;\n'}.get(r,'    struct slot w;\n')
        call='' if r=='none' else 'w = '
        m={'nothing':'','mut':'    mut(&z);\n','other':'    other();\n','mutrec':'    v = mutrec(&z);\n'}[mid]
        c='int z;\n'+P[0]+"struct slot { int *p; };\nvoid hide(int *d, int *g);\nvoid mut(int *d);\nvoid other(void);\nstruct slot mutrec(int *d);\n"+f"{R[0]} give(int *d, int *g);\nint f(int c{P[1]}) {{\n{dcl}    struct slot v;\n    int r;\n{P[7]}    {P[4]} = 10;\n    hide(&z, {P[5]});\n{m}    {call}give(&z, {P[5]});\n"+(f"    {R[3]}\n" if R[3] else '')+f"    r = {P[4]};\n    return r;\n}}\n"
        k="abstract resource stash(d: int32*);\nresource box(q: int32*) { owns *q; }\n"
        k+=f"extern void hide(int32* d, int32* g) {{ consumes *d; {mi} box(g); produces stash(d); }}\nextern void mut(int32* d) {{ owns stash(d); }}\nextern void other() {{ ensures 0 == 0; }}\nextern struct slot mutrec(int32* d) {{ consumes stash(d); produces stash(d); ensures 0 == 0; }}\n".replace('consumes stash(d); produces stash(d);','owns stash(d);')
        k+=f"extern {R[1]} give(int32* d, int32* g) {{ consumes stash(d); produces box(d); {mo} {R[2]} }}\n"
        U='' if raw else f"unfold(box({P[6]})); "
        k+=f"int32 f(int32 c{P[2]}) {{ consumes file::z; {P[3]} ensures result == {val}; }} by {{ step_until(call(hide, 0).entry); fold(box({P[6]})); step(); step_until(call(give, 0).entry); step(); {U}step_until(function.exit); close(); }}\n"
        exp = val==10 and mi=='moves_in' and keep==1 and mid in('nothing','other')
        emit(f"{p}.{mi}{oi}.{r}.{mid}.{val}",c,k,exp)
# B2: checked callees with bodies
def B(name,g,callee_c,callee_k,body,par_c,par_k,cl,claims,proof="step_until(function.exit); close();"):
    for v,e in claims:
        c=g+callee_c+f"int f({par_c}) {{\n{body}}}\n"
        k=callee_k+f"int32 f({par_k}) {{ {cl} ensures result == {v}; }}"+(f" by {{ {proof} }}\n" if proof else "\n")
        emit(name+f".{v}",c,k,e)
SL="struct slot { int *p; int v; };\n"
# writes the cell, then creates its record
B('wr_then_rec',SL,"struct slot cal(int *x) {\n    struct slot r;\n    *x = 7;\n    r.p = x;\n    r.v = 1;\n    return r;\n}\n","struct slot cal(int32* x) { owns *x; ensures *x == 7; ensures result.p == x; }\n","    struct slot w;\n    *a = 10;\n    w = cal(a);\n    return *a;\n","int *a","int32* a","owns *a;",[(10,0),(7,1)])
B('wr_after_rec',SL,"struct slot cal(int *x) {\n    struct slot r;\n    r.p = x;\n    r.v = 1;\n    *r.p = 7;\n    return r;\n}\n","struct slot cal(int32* x) { consumes *x; produces *result.p; ensures result.p == x; ensures *x == 7; }\n","    struct slot w;\n    *a = 10;\n    w = cal(a);\n    return *a;\n","int *a","int32* a","owns *a;",[(10,0),(7,1)])
B('silent',SL,"struct slot cal(int *x) {\n    struct slot r;\n    r.p = x;\n    r.v = 1;\n    *r.p = 7;\n    return r;\n}\n","struct slot cal(int32* x) { consumes *x; produces *result.p; ensures result.p == x; }\n","    struct slot w;\n    *a = 10;\n    w = cal(a);\n    return *a;\n","int *a","int32* a","owns *a;",[(10,0),(7,0)])
# frees the block and allocates another, with a cell the caller keeps beside it
RE="int *cal(int *x) {\n    int *q;\n    free(x);\n    q = malloc(4);\n    if (q != 0) { *q = 7; }\n    return q;\n}\n"
RK="int32* cal(int32* x) { consumes allocation(x, 4); consumes *x; if result != 0 { allocates(result, 4); produces *result; } }\n"
bo="    int *w;\n    *a = 10;\n    *b = 3;\n    w = cal(b);\n    if (w == 0) { return VAL; }\n    r = R;\n    free(w);\n    return r;\n"
for nm,R,cs in (('kept','*a',[(10,1),(7,0)]),('new','*w',[(7,0),(3,0),(10,0)])):
    for v,e in cs: B(f'realloc_{nm}','',RE,RK,"    int r;\n"+bo.replace('VAL',str(v)).replace('= R;',f'= {R};'),"int *a, int *b","int32* a, int32* b","owns *a; consumes allocation(b, 4); consumes *b;",[(v,e)],"")
# the same block twice, a returned pointer to the old block
B('old_ptr','',"int *cal(int *x) {\n    *x = 7;\n    return x;\n}\n","int32* cal(int32* x) { consumes *x; produces *result; ensures result == x; }\n","    int *w;\n    *a = 10;\n    w = cal(a);\n    w = cal(w);\n    return *a;\n","int *a","int32* a","consumes *a; produces *a;".replace('consumes *a; produces *a;','owns *a;'),[(10,0),(7,0)],"")
# a byte of the kept cell written through a char view by the callee
B("byte",SL+"union un { int i; unsigned char b[4]; };\n","struct slot cal(unsigned char *x) {\n    struct slot r;\n    x[0] = 7;\n    r.p = 0;\n    r.v = 1;\n    return r;\n}\n","struct slot cal(uint8* x) { owns x[0..1]; ensures x[0] == 7; }\n","    struct slot w;\n    u->i = 10;\n    w = cal(&u->b[0]);\n    return u->b[0];\n","union un *u","union un* u","owns *u;",[(10,0),(7,1)],"")
print(n)
