import os,shutil
shutil.rmtree('red2',ignore_errors=True); os.mkdir('red2')
V='struct vec { int *data; int len; int cap; };\n'; N='struct node { int value; struct node *next; };\n'
Vf='resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; }\n'
Cf='resource cellf(p: struct node*) { field v: int32; owns *p; fact p->value == v; }\n'
Ff='resource fixedf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..4]; fact p->len == len; }\n'
SS='resource slist(p: struct node*) { if p != 0 { owns p->value; owns p->next; owns slist(p->next); } }\n'
Lf='resource list_at(p: struct node*) {\n    field items: List<int32>;\n    match items {\n        List::Nil => { fact p == 0; },\n        List::Cons(value, rest) => { owns *p; owns tail: list_at(p->next); fact p != 0; fact p->value == value; fact tail.items == rest; },\n    }\n}\n'
h=lambda s:f"have {s} by {{ close(); }} "
X="step_until(function.exit); close();"
def P(name,st,res,ty,own,R,body,contract,proof,helper=('','')):
    open(f'red2/{name}.c','w').write(st+helper[0]+f"void f({ty} *n, int *q, int *z) {{ {body} }}\n")
    open(f'red2/{name}.click','w').write(f'import click::separation;\nverifying "{name}.c";\n{res}{helper[1]}void f({ty}* n, int32* q, int32* z) {{ owns {own}; owns *q; {contract} }} by {{ {proof} }}\n')
W='*q = 1;'
for k,(st,res,ty,own,R,nn) in {'vecf':(V,Vf,'struct vec','l: vecf(n)','l',''),'fixedf':(V,Ff,'struct vec','l: fixedf(n)','l',''),'cellf':(N,Cf,'struct node','l: cellf(n)','l',''),'slist':(N,SS,'struct node','slist(n)','slist(n)','requires n != 0; ')}.items():
    q=f'separate({R}, memory(*q))'; e=f'separate(memory(*q), at(function.entry, {R}))'; z=f'separate({R}, memory(*z))'; ez=f'separate(at(function.entry, {R}), memory(*z))'
    rz=nn+f'requires {z}; '
    w=f'with ({R}) {{ step(); }} '; o=f'unfold({R}); step(); fold({R}); '
    G=lambda n,c,p,b=W:P(f'{k}_{n}',st,res,ty,own,R,b,c,p)
    G('with_z',rz+f'ensures {z};',w+X)
    G('with_z_repentry',rz+f'ensures {ez};',w+X)
    G('with_z_rephave',rz+f'ensures {z};',h(z)+w+X)
    G('with_z_repboth',rz+f'ensures {z};',f'with ({R}) {{ step(); }} '+h(ez)+h(z)+X)
    G('refold_z',rz+f'ensures {z};',o+X)
    G('refold_z_repstepafter',rz+f'ensures {z};',f'unfold({R}); fold({R}); step(); '+X)
    G('refold_nowrite_z',rz+f'ensures {z};',f'unfold({R}); fold({R}); '+X)
    G('with_named',nn,w+h(e)+X)
    G('with_named_rep',nn,h(q)+w+h(e)+X)
    G('with_named_nowrite',nn,f'with ({R}) {{ }} '+h(e)+X)
    G('open_named',nn,f'unfold({R}); '+h(e)+f'fold({R}); '+X)
    G('open_named_rep',nn,h(q)+f'unfold({R}); '+h(e)+f'fold({R}); '+X)
    G('with_exit',nn+f'ensures {e};',w+X)
    G('with_exit_rep',nn+f'ensures {e};',h(q)+w+X)
    G('with_q',nn+f'ensures {q};',w+X)
    c=R if R!='l' else own[3:]; ci=c.replace('(n)','(p)'); bo=('m: ' if R=='l' else '')+ci
    P(f'{k}_call_named',st,res,ty,own,R,'bump(n);',nn,'step(); '+h(e)+X,(f'void bump({ty} *p) {{ }}\n',f'void bump({ty}* p) {{ owns {bo}; }} by {{ step_until(function.exit); close(); }}\n'))
    P(f'{k}_call_named_rep',st,res,ty,own,R,'bump(n);',nn,h(q)+'step(); '+h(e)+X,(f'void bump({ty} *p) {{ }}\n',f'void bump({ty}* p) {{ owns {bo}; }} by {{ step_until(function.exit); close(); }}\n'))
