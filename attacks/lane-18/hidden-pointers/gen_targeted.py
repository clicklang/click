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
P('a_two_with',X+Y+'fold(two(0)); with (two(0)) { '+SW(1)+'} unfold(two(0)); '+OPN,FK)
P('a_two_inner',X+Y+'fold(two(0)); with (two(0)) { let { q: p } = unfold(r(0)); with (sp(0)) { } fold(r(0)); '+SW(1)+'} unfold(two(0)); '+OPN,FK)
P('a_two_order',X+Y+'fold(two(0)); with (two(0)) { let { u: v } = unfold(sp(0)); let { q: p } = unfold(r(0)); unfold(leaf(p)); fold(r(0)); fold(leaf(p)); fold(sp(0)); } unfold(two(0)); '+OPN,FK)
P('a_withr','fold(leaf(x)); fold(r(0)); '+Y+'with (r(0)) { with (sp(0)) { } } '+SW(1)+OPN,FK)
# contents swapped while the hiding resource itself is the open one
P('a_open_self',X+'with (r(0)) { } with (r(0)) { have 0 == 0 by close(); } let { q: z } = unfold(r(0)); @',[('F','z == y'),('K','z == x')])
P('a_eqarg','fold(leaf(x)); fold(r(j)); fold(box(j)); fold(leaf(y)); fold(sp(0)); with (box(j)) { let { q: p } = unfold(r(j)); let { u: v } = unfold(sp(0)); unfold(leaf(p)); fold(r(0)); fold(leaf(p)); fold(sp(0)); } unfold(box(j)); let { q: z } = unfold(r(j)); @',FK,req='requires j == 0;')
P('a_eqwith','fold(leaf(x)); fold(r(0)); fold(box(0)); '+Y+'with (box(j)) { '+SW(1)+'} unfold(box(0)); '+OPN,FK,req='requires j == 0;')
P('a_eqtwo','fold(leaf(x)); fold(r(0)); fold(leaf(y)); fold(r(j)); with (r(j)) { } let { q: z } = unfold(r(0)); let { q: w } = unfold(r(j)); @',[('F','z == w'),('K','z != w')],req='requires j == 0;')
P('a_eqboxes','fold(leaf(x)); fold(r(0)); fold(box(0)); fold(leaf(y)); fold(r(0)); fold(box(0)); with (box(0)) { } unfold(box(0)); let { q: z } = unfold(r(0)); unfold(box(0)); let { q: w } = unfold(r(0)); @',[('F','z == w'),('K','z == y')])
P('a_moved','fold(leaf(x)); fold(r(0)); fold(box(0)); fold(leaf(y)); fold(r(0)); fold(box(j)); with (box(0)) { with (box(j)) { let { q: p } = unfold(r(0)); let { q: v } = unfold(r(0)); unfold(leaf(p)); fold(r(0)); fold(leaf(p)); fold(r(0)); } } unfold(box(0)); let { q: z } = unfold(r(0)); unfold(box(j)); let { q: w } = unfold(r(0)); @',[('F','z == w'),('K','z != w')],req='requires j == 0;')
P('a_nest_same','fold(leaf(x)); fold(r(0)); fold(leaf(y)); fold(r(0)); let { q: p } = unfold(r(0)); with (r(0)) { } fold(r(0)); let { q: z } = unfold(r(0)); let { q: w } = unfold(r(0)); @',[('F','z == w'),('K','z != w')])
P('a_call','fold(leaf(x)); fold(r(0)); fold(box(0)); '+Y+'with (box(0)) { step(swp); } unfold(box(0)); '+OPN,FK,ct='swp();',cpre='void swp() { }\n',extra='void swp() { owns r(0); owns sp(0); } by { '+SW(9)+'step_until(function.exit); close(); }\n')
P('a_callo','fold(leaf(x)); fold(r(0)); fold(box(0)); '+Y+'with (box(0)) { '+SW(1)+'step(other); } unfold(box(0)); '+OPN,FK,ct='other(o);')
P('a_branch','fold(leaf(x)); fold(r(0)); fold(box(0)); '+Y+'with (box(0)) { branch ensuring { owns r(0); owns sp(0); owns *o; } { true => { step(); '+SW(1)+'} false => { step(); } } } unfold(box(0)); '+OPN,FK,ct='if (cc) { *o = 1; } else { *o = 2; }')
P('a_branch_both','fold(leaf(x)); fold(r(0)); fold(box(0)); '+Y+'with (box(0)) { branch ensuring { owns r(0); owns sp(0); owns *o; } { true => { step(); '+SW(1)+'} false => { step(); '+SW(2)+'} } } unfold(box(0)); '+OPN,FK,ct='if (cc) { *o = 1; } else { *o = 2; }')
# --- (b) out of step
br='if (cc) { *o = 1; } else { *o = 2; }'
def J(nm,setup,ens,t,f,fin,claims,**k): P(nm,setup+f'branch ensuring {{ {ens} }} {{ true => {{ step(); {t} }} false => {{ step(); {f} }} }} '+fin,claims,ct=br,**k)
two2='fold(leaf(x)); fold(r(0)); fold(leaf(y)); fold(r(0)); '
sw2=lambda i:f'let {{ q: p{i} }} = unfold(r(0)); let {{ q: v{i} }} = unfold(r(0)); unfold(leaf(v{i})); fold(r(0)); fold(leaf(v{i})); fold(r(0)); '
fin2='let { q: z } = unfold(r(0)); let { q: w } = unfold(r(0)); @'
zw=[('F','z == w'),('K','z != w'),('G','z == x and w == x')]
J('b_eq_onearm',two2,'owns r(0); owns r(0); owns *o;',sw2(1),'',fin2,zw)
J('b_eq_both',two2,'owns r(0); owns r(0); owns *o;',sw2(1),sw2(2),fin2,zw)
J('b_eq_none',two2,'owns r(0); owns r(0); owns *o;','','',fin2,zw)
J('b_view',two2,'views *o; owns r(0); owns *o; owns r(0);',sw2(1),'',fin2,zw)
J('b_mix',X+Y,'owns *o; views *o; owns sp(0); owns r(0);',SW(1),'',OPN,[('F','z == x'),('K','z == y')])
J('b_eqarg','fold(leaf(x)); fold(r(0)); fold(leaf(y)); fold(r(j)); ','owns r(j); owns r(0); owns *o;','let { q: p1 } = unfold(r(0)); let { q: v1 } = unfold(r(j)); unfold(leaf(v1)); fold(r(j)); fold(leaf(v1)); fold(r(0)); ','','let { q: z } = unfold(r(0)); let { q: w } = unfold(r(j)); @',[('F','z == w'),('G','z == x'),('H','w == y'),('K','z != w')],req='requires j == 0;')
J('b_swapargs','fold(leaf(x)); fold(r(j)); fold(leaf(y)); fold(r(k)); ','owns r(j); owns r(k); owns *o;','let { q: p1 } = unfold(r(j)); let { q: v1 } = unfold(r(k)); unfold(leaf(v1)); fold(r(k)); fold(leaf(v1)); fold(r(j)); ','','let { q: z } = unfold(r(j)); let { q: w } = unfold(r(k)); @',[('F','z == w'),('G','z == x'),('H','w == y'),('K','z != w')])
J('b_named','fold(leaf(x)); let a = fold(r(0)); fold(leaf(y)); let b = fold(r(0)); ','owns a: r(0); owns b: r(0); owns *o;','let { q: p1 } = unfold(a); let { q: v1 } = unfold(b); unfold(leaf(p1)); let a = fold(r(0)); fold(leaf(p1)); let b = fold(r(0)); ','','let { q: z } = unfold(a); let { q: w } = unfold(b); @',[('F','z == w'),('G','z == x'),('H','w == y'),('K','z != w')])
J('b_fields','fold(leaf(x)); fold(r(0)); let b = fold(bf(0), { t: 0 }); '+Y,'owns b: bf(0); owns sp(0); owns *o;','unfold(b); '+SW(1)+'fold(b); ','','unfold(b); '+OPN,FK)
J('b_fields_with','fold(leaf(x)); fold(r(0)); let b = fold(bf(0), { t: 0 }); '+Y,'owns b: bf(0); owns sp(0); owns *o;','with (b) { '+SW(1)+'} ','with (b) { } ','unfold(b); '+OPN,FK)
J('b_two_fields','fold(leaf(x)); fold(r(0)); let a = fold(bf(0), { t: 0 }); fold(leaf(y)); fold(r(0)); let b = fold(bf(0), { t: 0 }); ','owns a: bf(0); owns b: bf(0); owns *o;','unfold(a); unfold(b); '+sw2(1)+'fold(b); fold(a); ','','unfold(a); let { q: z } = unfold(r(0)); unfold(b); let { q: w } = unfold(r(0)); @',[('F','z == w'),('G','z == x'),('H','w == y'),('K','z != w')])
# --- (c) stale nested entries
MK='fold(leaf(x)); fold(r(0)); let c0 = fold(bf(0), { t: 0 }); '
P('c_child_replaced',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); unfold(c1); '+SW(1)+'fold(c1); let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('c_child_with',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); with (c1) { '+SW(1)+'} let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('c_child_kept',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); let { ch: c1 } = unfold(b); let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,[('F','z == y'),('K','z == x')])
P('c_child_other',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); fold(leaf(y)); fold(r(0)); let d = fold(bf(0), { t: 0 }); let { ch: c1 } = unfold(b); let b = fold(bn(0), { t: 0, ch: d }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('c_two_children',MK+'fold(leaf(y)); fold(r(0)); let d = fold(bf(0), { t: 0 }); let b = fold(b2(0), { t: 0, c1: c0, c2: d }); let { c1: e, c2: g } = unfold(b); let b = fold(b2(0), { t: 0, c1: g, c2: e }); let { c1: h1, c2: h2 } = unfold(b); unfold(h1); let { q: z } = unfold(r(0)); unfold(h2); let { q: w } = unfold(r(0)); @',[('F','z == x'),('H','w == y'),('G','z == w'),('K','z == y and w == x')])
P('c_match',MK+Y+'let b = fold(bm(0), { m: Sh::A(0), ch: c0 }); let { ch: c1 } = unfold(b); unfold(c1); '+SW(1)+'fold(c1); let b = fold(bm(0), { m: Sh::B(0), ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('c_match_id',MK+Y+'let b = fold(bm(0), { m: Sh::A(0), ch: c0 }); let { ch: c1 } = unfold(b); let b = fold(bm(0), { m: Sh::B(0), ch: c1 }); let { ch: c2 } = unfold(b); fold(leaf(o)); let { u: v0 } = unfold(sp(0)); unfold(leaf(o)); fold(sp(0)); unfold(c2); '+SW(1)+'fold(c2); let b = fold(bm(0), { m: Sh::A(0), ch: c2 }); let { ch: c3 } = unfold(b); unfold(c3); '+OPN,FK)
P('c_sibling','fold(leaf(x)); fold(r(0)); '+Y+'let b = fold(bg(0), { t: 0 }); unfold(b); '+SW(1)+'fold(b); unfold(b); '+OPN,FK)
P('c_sibling_with','fold(leaf(x)); fold(r(0)); '+Y+'let b = fold(bg(0), { t: 0 }); with (b) { '+SW(1)+'} unfold(b); '+OPN,FK)
P('c_loopchild',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'loop { decreases 1 - i; invariant 0 <= i; owns b: bn(0); owns sp(0); initialize by { close(); } maintain by { let { ch: c1 } = unfold(b); unfold(c1); '+SW(1)+'fold(c1); fold(b); step(); close(); } } let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct='while (i < 1) { i = i + 1; }')
P('c_callchild',MK+Y+'step(swf, { b: c0 }); unfold(c0); '+OPN,FK,ct='swf();',cpre='void swf() { }\n',extra='void swf() { owns b: bf(0); owns sp(0); } by { unfold(b); '+SW(9)+'fold(b); step_until(function.exit); close(); }\n')
P('c_callout',MK+Y+'let b = fold(bn(0), { t: 0, ch: c0 }); let { ch: c1 } = unfold(b); step(swf, { b: c1 }); let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct='swf();',cpre='void swf() { }\n',extra='void swf() { owns b: bf(0); owns sp(0); } by { unfold(b); '+SW(9)+'fold(b); step_until(function.exit); close(); }\n')
P('c_observe',MK+Y+'observe(c0); unfold(c0); '+SW(1)+'fold(c0); observe(c0); unfold(c0); '+OPN,FK)

P('d_child_plain',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); unfold(c1); '+SW(1)+'fold(c1); fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('d_child_plain_with',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); with (c1) { '+SW(1)+'} fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('d_child_plain_kept',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); let { ch: c1 } = unfold(b); fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,[('F','z == y'),('K','z == x')])
P('d_child_twice',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+''.join('let { ch: c%d } = unfold(b); unfold(c%d); '%(i,i)+SW(i)+'fold(c%d); fold(b); '%i for i in (1,2,3))+'let { ch: c9 } = unfold(b); unfold(c9); '+OPN,FK)
P('d_child_join',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'branch ensuring { owns b: bn(0); owns sp(0); owns *o; } { true => { step(); let { ch: c1 } = unfold(b); unfold(c1); '+SW(1)+'fold(c1); fold(b); } false => { step(); } } let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct=br)
P('d_child_join_open',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); branch ensuring { owns c1: bf(0); owns sp(0); owns *o; } { true => { step(); unfold(c1); '+SW(1)+'fold(c1); } false => { step(); } } fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct=br)
P('d_child_joinif',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); if cc != 0 { step(); step(); unfold(c1); '+SW(1)+'fold(c1); } else { step(); step(); } fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct=br)
P('d_match_plain',MK+Y+'let b = fold(bm(0), { m: Sh::B(0), ch: c0 }); let { ch: c1 } = unfold(b); unfold(c1); '+SW(1)+'fold(c1); fold(b); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK)
P('d_two_moved',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); fold(leaf(y)); fold(r(0)); let d0 = fold(bf(0), { t: 0 }); let d = fold(bn(0), { t: 0, ch: d0 }); let { ch: c1 } = unfold(b); let { ch: d1 } = unfold(d); let b = fold(bn(0), { t: 0, ch: d1 }); let d = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); let { q: z } = unfold(r(0)); let { ch: d2 } = unfold(d); unfold(d2); let { q: w } = unfold(r(0)); @',[('F','z == x'),('H','w == y'),('G','z == w'),('K','z == y and w == x')])
P('d_two_moved_with',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); fold(leaf(y)); fold(r(0)); let d0 = fold(bf(0), { t: 0 }); let d = fold(bn(0), { t: 0, ch: d0 }); let { ch: c1 } = unfold(b); let { ch: d1 } = unfold(d); unfold(c1); unfold(d1); fold(d1); fold(c1); fold(b, { ch: c1 }); step_until(function.exit); let { q: z } = unfold(r(0)); @',[('F','z == x')])
