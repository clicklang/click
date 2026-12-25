import itertools,os,sys
out=sys.argv[1]; os.makedirs(out,exist_ok=True)
PL={
 'glob': dict(g='int s;\n',cp='',kp='',own='owns file::s;',lv='s',ad='&s',kad='&file::s',pre='',post=''),
 'ptr':  dict(g='',cp=', int *g0',kp=', int32* g0',own='owns *g0;',lv='*g0',ad='g0',kad='g0',pre='',post=''),
 'eq':   dict(g='',cp=', int *g0, int *q0',kp=', int32* g0, int32* q0',own='owns *g0; requires q0 == g0;',lv='*g0',ad='q0',kad='g0',pre='',post=''),
 'field':dict(g='struct two { int m; int n; };\n',cp=', struct two *t',kp=', struct two* t',own='owns *t;',lv='t->n',ad='&t->n',kad='&t->n',pre='',post=''),
 'arr':  dict(g='',cp=', int *a',kp=', int32* a',own='owns a[0..4];',lv='a[2]',ad='&a[2]',kad='&a[2]',pre='',post=''),
 'loc':  dict(g='',cp='',kp='',own='',lv='y',ad='&y',kad='&y',pre='    int y;\n',post=''),
 'uni':  dict(g='union un { int i; unsigned char b[4]; };\n',cp=', union un *u',kp=', union un* u',own='owns *u;',lv='u->i',ad='&u->i',kad='&u->i',pre='',post=''),
 'heap': dict(g='',cp='',kp='',own='',lv='*m',ad='m',kad='m',pre='    int *m = malloc(4);\n    if (m == 0) { return VAL; }\n',post='    free(m);\n'),
}
# how the callee gets the cell: C param, click param, clauses, true?
GV={
 'kept':('','','','',True),
 'owns':(', int *g',', int32* g','owns *g;','',False),
 'owns11':(', int *g',', int32* g','owns *g; ensures *g == 11;','',False),
 'cpres':(', int *g',', int32* g','consumes *g; produces *RP; ensures RP == g;','',False),
 'box':(', int *g',', int32* g','consumes box(g); produces box(g);','fold',False),
 'boxres':(', int *g',', int32* g','consumes box(g); produces box(RP); ensures RP == g;','fold',False),
 'keptbox':('','','','fold',True),
 'boxraw11':(', int *g',', int32* g','consumes box(g); produces *g; ensures *g == 11;','fold',False),
 'rawbox':(', int *g',', int32* g','consumes *g; produces box(g);','fold',False),
 'views':(', int *g',', int32* g','views *g;','',True),
}
RT={
 'none':('void','void','','',None),
 'rec':('struct slot','struct slot','ensures 0 == 0;','',"result.p"),
 'alloc':('int *','int32*','allocates(result, 4); produces *result; ensures result != 0;','free(w);',None),
}
SH=['one','two','branch','loop','wrap']
HN=int(os.environ.get('HN','2'))
n=0; idx=open(out+'/index.tsv','w')
for (p,P),(g,G),(r,R),sh in itertools.product(PL.items(),GV.items(),RT.items(),SH):
    gc,gk,gcl,fold,true=G; rc,rk,rcl,fr,rp=R
    if 'RP' in gcl:
        if rp is None: continue
        gcl=gcl.replace('RP',rp)
    if fold and sh in('loop','branch') or fold and g!='keptbox' and sh=='two' or p=='heap' and (fold or sh in('loop','branch')): continue
    if p in('heap',) and sh in('loop',) : pass
    for val,K in itertools.product((10,11),(2,3,4,5) if sh=='branch' else (0,)):
        exp = (val==10) if true else (val==11 and '11' in g)
        if sh=='branch' and '11' in g: exp=False
        if p=='heap' and False: pass
        passed=(', '+P['ad']) if gc else ''
        decl={'none':'','rec':'    struct slot w;\n','alloc':'    int *w;\n','both':'    struct slot w;\n'}[r]
        asg='' if r=='none' else 'w = '
        fn='mid' if sh=='wrap' else 'give'
        call=lambda ind:f"{ind}hide(&z);\n{ind}{asg}{fn}(&z{passed});\n"+(f"{ind}{fr}\n" if fr else '')
        body={'one':call('    '),'wrap':call('    '),'two':call('    ')*2,'branch':'    if (c) {\n'+call('        ')+'    }\n',
              'loop':'    i = 0;\n    while (i < c) {\n'+call('        ')+'        i = i + 1;\n    }\n'}[sh]
        loc=decl+'    int r;\n'+('    int i;\n' if sh=='loop' else '')
        c='int z;\n'+P['g']+'struct slot { int *p; };\nvoid hide(int *d);\n'+f"{rc} give(int *d{gc});\n"
        if sh=='wrap':
            c+=f"{rc} mid(int *d{gc}) {{\n    {'' if r=='none' else 'return '}give(d{', g' if gc else ''});\n}}\n"
        c+=f"int f(int *b, int c{P['cp']}) {{\n{loc}{P['pre'].replace('VAL',str(val))}    {P['lv']} = 10;\n{body}    r = {P['lv']};\n{P['post']}    return r;\n}}\n"
        cont=f"consumes stash(d); produces box(d); {gcl} {rcl}"+(" requires separate(memory(d[0..1]), memory(g[0..1]));" if sh=="wrap" and gc else "")
        k=f"abstract resource stash(d: int32*);\nresource box(q: int32*) {{ owns *q; }}\nextern void hide(int32* d) {{ consumes *d; produces stash(d); }}\nextern {rk} give(int32* d{gk}) {{ {cont} }}\n"
        if sh=='wrap': k+=f"{rk} mid(int32* d{gk}) {{ {cont} }}\n"
        klv=P['lv'].replace('s','file::s') if p=='glob' else P['lv']
        if fold:
            fnn=fn
            F=f"fold(box({P['kad']})); "; U=f"unfold(box({P['kad']})); "
            if g=='rawbox': F=''
            if g=='boxraw11': U=''
            last=1 if sh=='two' else 0
            pr=f"step_until(call({'hide' if g=='keptbox' else fnn}, 0).entry); {F}step_until(call({fnn}, {last}).entry); step(); {U}step_until(function.exit); close();"
        elif sh=='loop':
            pr=f"step_until(loop(0).entry); loop {{ decreases c - i; invariant i >= 0; invariant {klv} == {val}; }} step_until(function.exit); close();"
            c_req='requires c >= 0;'
        elif sh=='branch' or p=='heap':
            ns=(r!='none')+1+(HN if p=='heap' else 1+(p=='loc'))
            E='step_until(function.exit); close();'
            arms=('step_until(function.exit); close();',)*2
            if sh=='branch': pr='step(); '*ns+'branch { true => { '+'step(); '*K+'} false => { } } '+E
            else: pr='step(); '*ns+'branch { true => { '+E+' } false => { } } '+E
        else: pr="step_until(function.exit); close();"
        req='requires c >= 0;' if sh=='loop' else ''
        if sh=='loop' and val==11 and '11' in g: # needs an iteration
            exp=False
        k+=f"int32 f(int32* b, int32 c{P['kp']}) {{ consumes file::z; {P['own']} {req} ensures result == {val}; }} by {{ {pr} }}\n"
        name=f"{p}.{g}.{r}.{sh}.{val}{"k%d"%K if K else ""}"
        open(f"{out}/{name}.md",'w').write(f"# t\n\n```c filename=t.c\n{c}```\n\n```click\nverifying \"t.c\" as file;\n{k}```\n\n```expect\npass\n```\n")
        idx.write(f"{name}\t{int(exp)}\n"); n+=1
print(n)
