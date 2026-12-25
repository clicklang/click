import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
RS='''spec enum Sh { A(int32), B(int32), }
resource leaf(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
resource sp(k: int32) { let u: int32* where 0 == 0; owns leaf(u); }
resource box(k: int32) { owns r(k); }
resource two(k: int32) { owns r(k); owns sp(k); }
resource bf(k: int32) { field t: int32; owns r(k); }
resource bg(k: int32) { field t: int32; owns sp(k); owns r(k); }
resource bn(k: int32) { field t: int32; owns ch: bf(k); fact ch.t == t; }
resource bm(k: int32) { field m: Sh; match m { Sh::A(x) => { owns sp(k); owns ch: bf(k); fact ch.t == x; }, Sh::B(x) => { owns ch: bf(k); fact ch.t == x; }, } }
resource b2(k: int32) { field t: int32; owns c1: bf(k); owns c2: bf(k); fact c1.t == t; fact c2.t == t; }
'''
OT='void other(int32* o) { owns *o; } by { step_until(function.exit); close(); }\n'
def P(nm,body,claims,ct='',pre='step(); step(); ',req='',extra='',cpre=''):
    for sfx,cl in [('T','')]+[(a,f'have {b} by close();') for a,b in claims]:
        n=nm
        open(f'{n}_{sfx}.c','w').write('void other(int *o) { *o = 1; }\n'+cpre+f'int f(int *x, int *y, int *o, int cc, int j, int k) {{ int i; i = 0; {ct} return 0; }}')
        open(f'{n}_{sfx}.click','w').write(f'verifying "{n}_{sfx}.c";\n{RS}{OT}{extra}int32 f(int32* x, int32* y, int32* o, int32 cc, int32 j, int32 k) {{ consumes *x; consumes *y; owns *o; {req} ensures result == 0; }} by {{ {pre}{body.replace("@",cl)} step_until(function.exit); close(); }}')
X='fold(leaf(x)); fold(r(0)); '; Y='fold(leaf(y)); fold(sp(0)); '
SW=lambda i,k='0':f'let {{ q: p{i} }} = unfold(r({k})); let {{ u: v{i} }} = unfold(sp({k})); unfold(leaf(p{i})); fold(r({k})); fold(leaf(p{i})); fold(sp({k})); '
OPN='let { q: z } = unfold(r(0)); @'
FK=[('F','z == x'),('K','z == y')]
# --- (a)
br='if (cc) { *o = 1; } else { *o = 2; }'
MK='fold(leaf(x)); fold(r(0)); let c0 = fold(bf(0), { t: 0 }); '
RS+='resource tok(k: int32) { abstract; }\n' if False else ''
zw=[('F','z == w'),('G','z == x'),('H','w == y')]
fj='let { q: z } = unfold(r(j)); let { q: w } = unfold(r(k)); @'
mk='fold(leaf(x)); fold(r(j)); fold(leaf(y)); fold(r(k)); '
sw='let { q: p1 } = unfold(r(j)); let { q: v1 } = unfold(r(k)); unfold(leaf(v1)); fold(r(k)); fold(leaf(v1)); fold(r(j)); '
keep=[('F','z == w'),('G','z == y'),('H','w == x'),('K','z == x and w == y')]
def J(nm,setup,ens,t,f,fin,claims,**k): P(nm,setup+f'branch ensuring {{ {ens} }} {{ true => {{ step(); {t} }} false => {{ step(); {f} }} }} '+fin,claims,ct=br,**k)
own3='owns o[1..2]; '
for tag,t,cl in (('swap',sw,zw),('keep','',keep)):
    J(f'j_merge_{tag}',mk,'owns o[0..1]; owns o[1..2]; owns r(j); owns r(k);',t,'',fj,cl,req=own3)
    J(f'j_split_{tag}',mk,'owns r(j); owns o[0..2]; owns r(k);',t,'',fj,cl,req=own3)
    J(f'j_dupview_{tag}',mk,'owns r(k); views *o; owns *o; views *o; owns r(j);',t,'',fj,cl)
    J(f'j_empty_{tag}',mk,'owns o[1..1]; owns r(k); owns o[0..1]; owns o[1..1]; owns r(j);',t,'',fj,cl)
    J(f'j_guard_{tag}',mk,'if cc != 0 { owns *o; } owns r(k); owns r(j);',t,'',fj,cl)
    J(f'j_count_{tag}',mk,'owns 1 of r(k); owns *o; owns r(j);',t,'',fj,cl)
    J(f'j_argread_{tag}',mk,'owns *o; owns r(k); owns r(j); j == old(j);',t,'',fj,cl)
    J(f'j_partial_{tag}',mk,'owns *o; owns r(k);',t if tag=='keep' else 'let { q: v1 } = unfold(r(k)); fold(r(k)); ','','let { q: w } = unfold(r(k)); @',[('F','w == x')] if tag=='keep' else [('F','w == x')])
# argument value changed so that a clause names the other resource in one arm
J('j_index','int32'and mk,'owns *o; owns r(j); owns r(k);','','',fj,keep)
P('j_exprarg','fold(leaf(x)); fold(r(1)); fold(leaf(y)); fold(r(2)); branch ensuring { owns *o; 1 <= *o and *o <= 2; owns r(*o); owns r(3 - *o); } { true => { step(); } false => { step(); } } let { q: z } = unfold(r(*o)); let { q: w } = unfold(r(3 - *o)); @',[('F','z == x'),('G','z == y'),('H','z == w')],ct=br)
# twins with the child's field carried
P('d_join_open',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); branch ensuring { owns c1: bf(0); c1.t == 0; owns sp(0); owns *o; } { true => { step(); unfold(c1); '+SW(1)+'fold(c1); } false => { step(); } } let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct=br)
P('d_callout',MK+Y+'let b = fold(bn(0), { t: 0, ch: c0 }); let { ch: c1 } = unfold(b); step(swf, { b: c1 }); let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct='swf();',cpre='void swf() { }\n',extra='void swf() { owns b: bf(0); owns sp(0); ensures b.t == old(b.t); } by { unfold(b); '+SW(9)+'fold(b); step_until(function.exit); close(); }\n')
P('d_named','fold(leaf(x)); let a = fold(r(0)); fold(leaf(y)); let e = fold(r(0)); branch ensuring { owns a: r(0); owns e: r(0); owns *o; } { true => { step(); } false => { step(); } } let { q: z } = unfold(a); let { q: w } = unfold(e); @',[('F','z == w'),('G','z == y'),('H','w == x'),('K','z == x')],ct=br)
P('d_named_swap','fold(leaf(x)); let a = fold(r(0)); fold(leaf(y)); let e = fold(r(0)); let { q: p } = unfold(a); let { q: v } = unfold(e); unfold(leaf(v)); let e = fold(r(0)); fold(leaf(v)); let a = fold(r(0)); let { q: z } = unfold(a); let { q: w } = unfold(e); @',[('F','z == w'),('G','z == x'),('H','w == y'),('K','z == y and w == x')])
