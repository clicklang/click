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
MK='fold(leaf(x)); fold(r(0)); let c0 = fold(bf(0), { t: 0 }); '
SWP=dict(cpre='void swp() { }\n',extra='void swp() { owns r(0); owns sp(0); } by { '+SW(9)+'step_until(function.exit); close(); }\n')
rq=[('F','r(0).q == x'),('K','r(0).q == y')]
# read by name while closed
P('e_plain',X+Y+SW(1)+'@',rq)
P('e_with',X+Y+'fold(two(0)); with (two(0)) { '+SW(1)+'} unfold(two(0)); @',rq)
P('e_in',X+Y+'fold(two(0)); with (two(0)) { '+SW(1)+'@ } ',rq)
P('e_outer',X+'fold(box(0)); '+Y+'with (box(0)) { '+SW(1)+'} unfold(box(0)); @',rq)
P('e_join',X+Y+'branch ensuring { owns r(0); owns sp(0); owns *o; } { true => { step(); '+SW(1)+'} false => { step(); } } @',rq,ct='if (cc) { *o = 1; } else { *o = 2; }')
P('e_field',X+Y+'let b = fold(bf(0), { t: 0 }); with (b) { '+SW(1)+'} unfold(b); @',rq)
P('e_call',X+Y+'step(swp); @',rq,ct='swp();',**SWP)
P('e_second','fold(leaf(x)); fold(r(0)); fold(leaf(y)); fold(r(0)); let { q: z } = unfold(r(0)); @',[('F','r(0).q == z'),('K','r(0).q != z')])
P('e_second_box','fold(leaf(x)); fold(r(0)); fold(box(0)); fold(leaf(y)); fold(r(0)); with (box(0)) { have 0 == 0 by close(); } let { q: z } = unfold(r(0)); unfold(box(0)); @',[('F','r(0).q == z'),('K','r(0).q != z')])
P('e_in_two','fold(leaf(x)); fold(r(0)); fold(box(0)); fold(leaf(y)); fold(r(0)); with (box(0)) { let { q: z } = unfold(r(0)); @ fold(r(0)); }',[('F','r(0).q == z'),('K','r(0).q != z')])
# contract over names
def K(nm,clause_T,cl_F,body,ct='',cpre='',extra='',own='owns r(0); owns sp(0);'):
    for s,c in (('T',clause_T),('F',cl_F)):
        n=nm; open(f'{n}_{s}.c','w').write('void other(int *o) { *o = 1; }\n'+cpre+f'int f(int *x, int *y, int *o, int cc, int j, int k) {{ int i; i = 0; {ct} return 0; }}')
        open(f'{n}_{s}.click','w').write(f'verifying "{n}_{s}.c";\n{RS}{OT}{extra}int32 f(int32* x, int32* y, int32* o, int32 cc, int32 j, int32 k) {{ {own} owns *o; {c} ensures result == 0; }} by {{ step(); step(); {body} step_until(function.exit); close(); }}')
K('k_plain','','ensures r(0).q == old(r(0).q);',SW(1))
K('k_with','','ensures b.t == old(b.t); ensures 0 == 1 or r(0).q == old(r(0).q);','with (b) { }',own='owns b: bf(0); owns r(0);')
K('k_swapwith','','ensures r(0).q == old(r(0).q);','with (r(0)) { } '+SW(1)+'with (r(0)) { }')
# events nested in with
NEST=[('call','step(swp);','swp();',SWP),('loop','loop { decreases 1 - i; invariant 0 <= i; owns r(0); owns sp(0); initialize by { close(); } maintain by { '+SW(1)+'step(); close(); } }','while (i < 1) { i = i + 1; }',{}),
 ('armcall','branch ensuring { owns r(0); owns sp(0); owns *o; } { true => { step(); step(swp); } false => { step(); } }','if (cc) { *o = 1; swp(); } else { *o = 2; }',SWP),
 ('swapcall',SW(1)+'step(swp);','swp();',SWP),
 ('swapcallswap',SW(1)+'step(swp); '+SW(2),'swp();',SWP),
 ('loopkeep',SW(1)+'loop { decreases 1 - i; invariant 0 <= i; owns r(0); owns sp(0); initialize by { close(); } maintain by { step(); close(); } }','while (i < 1) { i = i + 1; }',{})]
for en,pf,ct,kw in NEST:
    P('n_box_'+en,X+'fold(box(0)); '+Y+'with (box(0)) { '+pf+' } unfold(box(0)); '+OPN,FK,ct=ct,**kw)
    P('n_bf_'+en,X+'let b = fold(bf(0), { t: 0 }); '+Y+'with (b) { '+pf+' } unfold(b); '+OPN,FK,ct=ct,**kw)
    P('n_two_'+en,X+Y+'fold(two(0)); with (two(0)) { '+pf+' } unfold(two(0)); '+OPN,FK,ct=ct,**kw)
    P('n_bg_'+en,X+Y+'let b = fold(bg(0), { t: 0 }); with (b) { '+pf+' } unfold(b); '+OPN,FK,ct=ct,**kw)
    P('n_child_'+en,MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); with (c1) { '+pf+' } fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct=ct,**kw)
    P('n_armbox_'+en,X+'fold(box(0)); '+Y+'with (box(0)) { } '+'unfold(box(0)); '+pf+' fold(box(0)); with (box(0)) { } unfold(box(0)); '+OPN,FK,ct=ct,**kw)
