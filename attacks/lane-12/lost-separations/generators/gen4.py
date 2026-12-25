import os,shutil
d='g4'; shutil.rmtree(d,ignore_errors=True); os.mkdir(d)
V='struct vec { int *data; int len; int cap; };\n'; N='struct node { int value; struct node *next; };\n'; B=V+'struct box { int tag; struct vec *v; };\n'
F="fact 0 <= p->len; fact 1 <= p->cap; fact p->cap <= 1000; "
R={ # name: struct, decl, ty, own, ref, payload writes while open, nn
'vec':(V,'resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; '+F+'}\n','struct vec','vec(n)','vec(n)',{'elem':'n->data[0] = 4;','len':'n->len = 0;','same':'n->cap = n->cap;'},''),
'vecf':(V,'resource vecf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..p->cap]; fact p->cap == cap; '+F+'}\n','struct vec','l: vecf(n)','l',{'elem':'n->data[0] = 4;','len':'n->len = 0;','same':'n->cap = n->cap;'},''),
'vecsplit':(V,'resource vecs(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..p->cap]; fact p->cap == cap; '+F+'}\n','struct vec','l: vecs(n)','l',{'elem':'n->data[0] = 4;','len':'n->len = 0;','same':'n->cap = n->cap;'},''),
'fixed':(V,'resource fixed(p: struct vec*) { owns *p; owns p->data[0..4]; }\n','struct vec','fixed(n)','fixed(n)',{'elem':'n->data[0] = 4;','len':'n->len = 0;','same':'n->data = n->data;'},''),
'fixedf':(V,'resource fixedf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }\n','struct vec','l: fixedf(n)','l',{'elem':'n->data[0] = 4;','len':'n->len = 0;','same':'n->data = n->data;'},''),
'slist':(N,'resource slist(p: struct node*) { if p != 0 { owns *p; owns slist(p->next); } }\n','struct node','slist(n)','slist(n)',{'val':'n->value = 4;','same':'n->next = n->next;'},'requires n != 0; '),
'box':(B,'resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; '+F+'}\nresource box(p: struct box*) { owns *p; owns vec(p->v); }\n','struct box','box(n)','box(n)',{'tag':'n->tag = 4;','same':'n->v = n->v;'},''),
'boxf':(B,'resource vecf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..p->cap]; fact p->cap == cap; '+F+'}\nresource boxf(p: struct box*) { field size: int32; owns *p; owns inner: vecf(p->v); fact inner.cap == size; }\n','struct box','l: boxf(n)','l',{'tag':'n->tag = 4;','same':'n->v = n->v;'},''),
}
H='void touch(int *x) { *x = 5; }\n'; HK='void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }\n'
h=lambda s:f'have {s} by {{ close(); }}\n'
X='step_until(function.exit);\nclose();\n'
def out(f,st,decl,ty,body,ct,pr,helper=False,params='int *q, int *z, int k',kp='int32* q, int32* z, int32 k'):
    open(f'{d}/{f}.c','w').write(st+(H if helper else '')+f'void f({ty} *n, {params}) {{\n    {body}\n}}\n')
    open(f'{d}/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{decl}{HK if helper else ""}void f({ty}* n, {kp}) {{\n{ct}}} by {{\n{pr}}}\n')
for n,(st,decl,ty,own,r,pay,nn) in R.items():
    z=f'separate({r}, memory(*z))'; e=f'separate(at(function.entry, {r}), memory(*z))'; q=f'separate(memory(*q), at(function.entry, {r}))'; c=f'contains({r}, memory(*z))'
    base=f'owns {own};\nowns *q;\n{nn}\n'; W={'q':'*q = 1;',**pay}
    writes={k:(v,1,False) for k,v in W.items()}
    ks=list(pay); writes['two']=(W['q']+' '+W[ks[0]]+' '+W['q'],3,False); writes['mix']=(W[ks[0]]+' '+W[ks[-1]],2,False)
    writes['call']=('touch(q);',1,True); 
    opens={'unfold':lambda b:f'unfold({r});\n{b}fold({r});\n'}
    if n!='slist': opens['with']=lambda b:f'with ({r}) {{\n{b}}}\n'
    for wn,(body,steps,hp) in writes.items():
        for on,o in opens.items():
            s='step();\n'*steps; T=f'{n}__{on}_{wn}__'
            out(T+'z',st,decl,ty,body,base+f'requires {z};\nensures {z};\n',o(s)+X,hp)
            out(T+'contains',st,decl,ty,body,base+f'requires {c};\nensures {c};\n',o(s)+X,hp)
            out(T+'named',st,decl,ty,body,base+f'ensures {q};\n',o(s)+X,hp)
            out(T+'namedz',st,decl,ty,body,base+f'requires {z};\nensures {e};\n',o(s)+X,hp)
            out(T+'after',st,decl,ty,body+' *q = 9;',base+f'requires {z};\nensures {z};\n',o(s)+h(z)+'step();\n'+h(z)+X,hp)
            out(T+'twice',st,decl,ty,body+' '+body,base+f'requires {z};\nensures {z};\n',o(s)+o(s)+X,hp)
            out(T+'branch',st,decl,ty,f'if (k) {{ {body} }}',base+f'requires {z};\nensures {z};\n',f'if k != 0 {{\n step();\n{o(s)}{X}}} else {{\n{X}}}\n',hp)
            if n!='slist' or True:
                lb=o(s)
                out(T+'loop',st,decl,ty,f'int i = 0; while (i < 3) {{ {body} i = i + 1; }}',base+f'requires {z};\nensures {z};\n',f'step_until(loop(0).entry);\nloop {{\ninvariant 0 <= i;\ninvariant i <= 3;\ninvariant {z};\ndecreases 3 - i;\nowns *q;\nowns {own};\nmaintain by {{ {lb}step();\nclose(); }}\n}}\n'+X,hp)
# nested: open the child inside the parent
for n in ('box','boxf'):
    st,decl,ty,own,r,pay,nn=R[n]; z=f'separate({r}, memory(*z))'; q=f'separate(memory(*q), at(function.entry, {r}))'; base=f'owns {own};\nowns *q;\n'
    if n=='box': op=f'unfold(box(n));\nunfold(vec(n->v));\n'; cl='fold(vec(n->v));\nfold(box(n));\n'
    else: op='let { inner: w } = unfold(l);\nunfold(w);\n'; cl='fold(w);\nfold(l);\n'
    for wn,b in {'q':'*q = 1;','elem':'n->v->data[0] = 4;','len':'n->v->len = 0;','tag':'n->tag = 1;'}.items():
        out(f'{n}__nested_{wn}__z',st,decl,ty,b,base+f'requires {z};\nensures {z};\n',op+'step();\n'+cl+X)
        out(f'{n}__nested_{wn}__named',st,decl,ty,b,base+f'ensures {q};\n',op+'step();\n'+cl+X)
# FALSE: the write moves what the resource covers. _ok drops the claim and must verify.
def false(name,st,decl,ty,own,r,extra,body,pr,params,kp,nn='',ens=''):
    z=f'separate({r}, memory(*z))'
    for t,rq,en in (('FALSE',f'requires {z};\n',f'ensures {z};\n'),('ok','','')):
        out(f'{name}__{t}',st,decl,ty,body,f'owns {own};\nowns *q;\n{nn}{extra}{rq}{en}{ens}',pr+X,False,params,kp)
pv,kv='int *q, int *z, int *m, int *d','int32* q, int32* z, int32* m, int32* d'
for n in ('fixed','fixedf'):
    st,decl,ty,own,r,pay,nn=R[n]
    ex='requires n->data == d;\nconsumes m[0..4];\nproduces d[0..4];\n'
    for wn,(b,s) in {'swap':('n->data = m;',1),'q_swap':('*q = 1; n->data = m;',2),'swap_q':('n->data = m; *q = 1;',2),'swap_len':('n->data = m; n->len = 0;',2)}.items():
        for on,p in {'unfold':f'unfold({r});\n'+'step();\n'*s+f'fold({r});\n','with':f'with ({r}) {{\n'+'step();\n'*s+'}\n'}.items():
            false(f'{n}_{on}_{wn}',st,decl,ty,own,r,ex,b,p,pv,kv)
    b='n->data = m; *q = 1; *q = 2;'; false(f'{n}_swap_then_scope',st,decl,ty,own,r,ex,b,f'unfold({r});\nstep();\nfold({r});\nwith ({r}) {{\nstep();\n}}\n',pv,kv)
    false(f'{n}_scope_then_swap',st,decl,ty,own,r,ex,'*q = 1; n->data = m; *q = 2;',f'with ({r}) {{\nstep();\n}}\nunfold({r});\nstep();\nfold({r});\n',pv,kv)
st,decl,ty,own,r,pay,nn=R['slist']; lp,lk='int *q, int *z, struct node *m','int32* q, int32* z, struct node* m'
ex='consumes slist(m);\nproduces slist(old(n->next));\n'
for wn,(b,s) in {'relink':('n->next = m;',1),'q_relink':('*q = 1; n->next = m;',2),'relink_q':('n->next = m; *q = 1;',2)}.items():
    false(f'slist_{wn}',st,decl,ty,own,r,ex,b,f'unfold({r});\n'+'step();\n'*s+f'fold({r});\n',lp,lk,nn)
for n in ('vec',):
    st,decl,ty,own,r,pay,nn=R[n]
    ex='requires n->cap < 1000;\nconsumes n->data[n->cap..n->cap + 1];\n'
    for wn,(b,s) in {'grow':('n->cap = n->cap + 1;',1),'q_grow':('*q = 1; n->cap = n->cap + 1;',2),'grow_q':('n->cap = n->cap + 1; *q = 1;',2)}.items():
        for on,p in {'unfold':f'unfold({r});\n'+'step();\n'*s+f'fold({r});\n','with':f'with ({r}) {{\n'+'step();\n'*s+'}\n'}.items():
            false(f'{n}_{on}_{wn}',st,decl,ty,own,r,ex,b,p,pv,kv)
