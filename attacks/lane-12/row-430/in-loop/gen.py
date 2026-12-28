import os,shutil,itertools
for d in os.listdir('.'):
    if os.path.isdir(d): shutil.rmtree(d)
RES={
'field':'resource blk(q: int32*) { field v: int32; owns q[0..1]; owns allocation(q, 4); fact q != 0; }\n',
'plain':'resource blk(q: int32*) { owns q[0..1]; owns allocation(q, 4); fact q != 0; }\n',
'raw':'',
}
# statements: ('new',t) ('mk',v) ('drop',v) ('set',a,b) ('ifk1',[..]) ('break',)
N,M,D,A,I,B=(lambda t:('new',t)),(lambda v:('mk',v)),(lambda v:('drop',v)),(lambda a,b:('set',a,b)),(lambda *b:('if',b)),('break',)
def rd(a,b): return ('decl',a,b)
SH={ # body, owned by loop, invariants, p usable, r usable
'scratch':([N('t'),D('t')],'c',['c == p'],1,1),
'scratchold':([N('t'),D('t')],'c',['c == old(p)'],1,1),
'scratchset':([N('t'),D('t'),A('c','p')],'c',['c == p'],1,1),
'scratchbare':([N('t'),D('t')],'c',[],1,1),
'scratchboth':([N('t'),D('t')],'cd',['c == p','d == r'],1,1),
'scratchframe':([N('t'),D('t')],'',[],1,1),
'scratchtwo':([N('t'),N('s'),D('t'),D('s')],'c',['c == p'],1,1),
'nofree':([A('c','p')],'c',['c == p'],1,1),
'nofreebare':([A('u','k')],'c',[],1,1),
'breakscratch':([N('t'),D('t'),I(B)],'c',['c == p'],1,1),
'replace':([D('c'),M('c')],'c',[],0,1),
'replacefirst':([N('t'),D('c'),A('c','t')],'c',[],0,1),
'condreplace':([I(D('c'),M('c'))],'c',[],0,1),
'breakreplace':([D('c'),M('c'),I(B)],'c',[],0,1),
'breakreplace2':([I(D('c'),M('c'),B)],'c',[],0,1),
'replaceother':([D('d'),M('d')],'cd',['c == p'],1,0),
'replaceotherbare':([D('d'),M('d')],'cd',[],1,0),
'replaceotherframe':([D('d'),M('d')],'d',[],1,0),
'swap':([rd('t','c'),A('c','d'),A('d','t'),N('s'),D('s')],'cd',[],1,1),
'swapinv':([rd('t','c'),A('c','d'),A('d','t'),N('s'),D('s')],'cd',['c == p and d == r or c == r and d == p'],1,1),
'rotate':([rd('t','c'),A('c','d'),A('d','t'),D('d'),M('d')],'cd',[],0,0),
}
USE={
 'p':('','u = p == 0;',lambda a,b:a),
 'palias':('int *o = p;','u = o == 0;',lambda a,b:a),
 #'pcell':('int *o = p; int **oo = &o;','u = *oo == 0;',lambda a,b:a),
 'r':('','u = r == 0;',lambda a,b:b),
 #'c':('','u = c == 0;',lambda a,b:1),
 'd':('','u = d == 0;',lambda a,b:1),
 #'pr':('','u = p == r;',lambda a,b:a and b),
}
n=[0]
def c(b):
    o=''
    for s in b:
        o+={'new':lambda:f'int *{s[1]} = mk();','mk':lambda:f'{s[1]} = mk();','drop':lambda:f'drop({s[1]});','set':lambda:f'{s[1]} = {s[2]};','decl':lambda:f'int *{s[1]} = {s[2]};','if':lambda:'if (k == 1) { '+c(s[1])+' }','break':lambda:'break;'}[s[0]]()+' '
    return o
def tac(b,H,ind):
    o=''
    for i,s in enumerate(b):
        P=lambda x:ind+x+'\n'
        if s[0] in('new','mk'):
            n[0]+=1; h=f'b{n[0]}'; H[s[1]]=h
            o+=(P('step();') if s[0]=='new' else '')+P(f'let {{ h: {h} }} = step(mk, {{}});')+P('step();')
        elif s[0]=='drop': o+=P(f'step(drop, {{ h: {H[s[1]]} }});')
        elif s[0]=='set': o+=P('step();'); H[s[1]]=H.get(s[2])
        elif s[0]=='decl': o+=P('step();')*2; H[s[1]]=H.get(s[2])
        elif s[0]=='break': o+=P('step();'); return o,1
        elif s[0]=='if':
            a,br=tac(s[1],dict(H),ind+'    '); a=a if s[1][0][0]=='set' else ind+'    step();\n'+a; r,b2=tac(b[i+1:],dict(H),ind+'    ')
            o+=P('if k == 1 {')+(a if br else a.replace(ind+'    step_until(loop.back_edge);\n','')+r)+P('} else {')+r+P('}'); return o,1
    o+=ind+'step_until(loop.back_edge);\n'
    return o,0
truth=open('truth','w')
for (rk,rdf),(sn,(body,own,inv,tp,tr)),(un,(ud,use,tf)) in itertools.product(RES.items(),SH.items(),USE.items()):
  for loops in ('once','nest','then','head','tail'):
    if loops=='nest' and ('break' in sn or rk=='field'): continue
    if loops=='then' and rk=='field' and 0: continue
    pre=loops=='head'; post=loops=='tail'
    if (pre or post) and ('break' in sn or un=='palias'): continue
    name=f'{rk}_{sn}_{un}_{loops}'; t=int(bool(tf(tp,tr))); os.makedirs(name)
    inner=c(body) if loops!='nest' else 'int j = 0; while (j < 2) { %sj = j + 1; } '%c(body)
    U='u = %s == 0; '%{'p':'p','r':'r','d':'d','palias':'o'}[un]
    if pre: inner=U+inner; use='u = 1;'
    if post: inner=inner+U; use='u = 1;'
    # "then": a later loop frees only a scratch block, holding the same members
    second='' if loops!='then' else 'int m = 2; while (m > 0) { int *z = mk(); drop(z); m = m - 1; }\n    '
    open(name+'/t.c','w').write(f'''int *mk(void);
void drop(int *n);
int f(int *p, int *r, int k) {{
    int u = 0; int *c = p; int *d = r; {ud}
    while (k > 0) {{ {inner}k = k - 1; }}
    {second}{use}
    drop(c); drop(d);
    return 0;
}}
''')
    nm={'c':'w','d':'x','p':'w','r':'x'}
    def cl(o,h=None): return f'{h or nm.get(o)}: blk({o})' if rk=='field' else f'blk({o})' if rk=='plain' else None
    def clause(kw,o,ind,h=None):
        return f'{ind}{kw} {cl(o,h)};\n' if rk!='raw' else f'{ind}{kw} {o}[0..1];\n{ind}{kw} allocation({o}, 4);\n'
    ow=lambda ind:''.join(clause('owns',o,ind) for o in own)+''.join(f'{ind}invariant {i};\n' for i in inv)
    I8=' '*8; J=' '*12; K=' '*16
    if rk=='field': mt=f'{I8}maintain by {{\n{tac([('set','u','1')]*pre+body+[('set','u','1')]*post,{"c":"w","d":"x"},J)[0]}{I8}}}\n'
    elif loops=='nest': mt=f'{I8}maintain by {{\n{J}step_until(loop(1).entry);\n{J}loop {{\n{K}decreases 2 - j;\n{K}invariant 0 <= j and j <= 2;\n{ow(K)}{J}}}\n{I8}}}\n'
    else: mt=''
    # maintenance of the invariant nested loop keeps k
    if loops=='nest': mt=mt.replace('j <= 2;\n','j <= 2;\n'+K+'invariant k > 0;\n')
    lp=f'    loop {{\n{I8}decreases k;\n{ow(I8)}{mt}    }}\n'
    if loops=='then':
        m2=f'{I8}maintain by {{\n{tac([N("z"),D("z")],{},J)[0]}{I8}}}\n' if rk=='field' else ''
        lp+=f'    step_until(loop(1).entry);\n    loop {{\n{I8}decreases m;\n{ow(I8)}{m2}    }}\n'
    end='    step_until(function.exit);\n' if rk!='field' else '    step();\n    step(drop, { h: w });\n    step(drop, { h: x });\n    step_until(function.exit);\n'
    mk={'field':'produces h: blk(result);','plain':'produces blk(result);','raw':'produces result[0..1]; produces allocation(result, 4); ensures result != 0;'}[rk]
    dr={'field':'consumes h: blk(n);','plain':'consumes blk(n);','raw':'consumes n[0..1]; consumes allocation(n, 4); requires n != 0;'}[rk]
    ex='' 
    if rk=='raw':
        ex='    requires p != 0;\n    requires r != 0;\n'
        lp=lp.replace(f'{I8}decreases k;\n',f'{I8}decreases k;\n{I8}invariant c != 0 and d != 0;\n').replace(f'{I8}decreases m;\n',f'{I8}decreases m;\n{I8}invariant c != 0 and d != 0;\n').replace(f'{K}decreases 2 - j;\n',f'{K}decreases 2 - j;\n{K}invariant c != 0 and d != 0;\n')
    open(name+'/a.click','w').write(f'''verifying "t.c";
{rdf}extern int32* mk() {{ {mk} }}
extern void drop(int32* n) {{ {dr} }}
int32 f(int32* p, int32* r, int32 k) {{
{clause('consumes','p','    ')}{clause('consumes','r','    ')}{ex}    ensures 0 == 0;
}} by {{
    step_until(loop(0).entry);
{lp}{end}    close();
}}
''')
    truth.write(f'{name} {t} {rk}_{loops} {sn} {un}\n')
