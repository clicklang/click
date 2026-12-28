B={'a_part':('int *','int32*','field v: int32; owns allocation(p, 8); owns p[0..1];'),
'b_full':('int *','int32*','field v: int32; owns allocation(p, 8); owns p[0..2];'),
'c_split':('int *','int32*','field v: int32; owns allocation(p, 8); owns p[0..1]; owns p[1..2];'),
'd_struct':('struct s *','struct s*','field v: int32; owns allocation(p, sizeof(struct s)); owns p->v; owns p->w;'),
'e_whole':('struct s *','struct s*','field v: int32; owns allocation(p, sizeof(struct s)); owns *p;'),
'f_structpart':('struct s *','struct s*','field v: int32; owns allocation(p, sizeof(struct s)); owns p->v;'),
}
for n,(c,k,b) in B.items():
  for fact in (0,1):
    for body,req,lab in (('drop(q);','','ok'),('drop(q); return %s;'%('*q' if c=='int *' else 'q->v'),'','badread'),('drop(q); drop(q);','','baddouble')):
      N=f'{n}{fact}_{lab}'
      ret='int' if lab=='badread' else 'void'
      open(N+'.c','w').write(f'struct s {{ int v; int w; }};\nvoid drop({c}p);\n{ret} f({c}p, {c}q) {{ {body} }}\n')
      bb=b+(' fact %s == v;'%('p[0]' if c=='int *' else 'p->v') if fact else '')
      open(N+'.click','w').write(f'''verifying "{N}.c";
resource blk(p: {k}) {{ {bb} }}
extern void drop({k} p) {{ consumes z: blk(p); }}
{'int32' if ret=='int' else 'void'} f({k} p, {k} q) {{ owns h: blk(p); consumes k: blk(q); ensures 0 == 0; }} by {{
    step(drop, {{ z: k }});
    step_until(function.exit);
    close();
}}
''' if lab!='x' else '')
# A kept cell that may be the other part of the freed block: must stay refused.
for n,c,k,b in (('t_part','int *','int32*','field v: int32; owns allocation(p, 8); owns p[0..1];'),('t_struct','struct s *','struct s*','field v: int32; owns allocation(p, sizeof(struct s)); owns p->v;')):
    N=f'{n}_badtail'
    open(N+'.c','w').write(f'struct s {{ int v; int w; }};\nvoid drop({c}p);\nvoid f(int *r, {c}q) {{ drop(q); }}\n')
    open(N+'.click','w').write(f'''verifying "{N}.c";
resource blk(p: {k}) {{ {b} }}
resource tail(r: int32*) {{ field v: int32; owns *r; }}
extern void drop({k} p) {{ consumes z: blk(p); }}
void f(int32* r, {k} q) {{ owns h: tail(r); consumes k: blk(q); ensures 0 == 0; }} by {{
    step(drop, {{ z: k }});
    step_until(function.exit);
    close();
}}
''')
