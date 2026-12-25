import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
RS='''resource leaf(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
resource sp(k: int32) { let u: int32* where 0 == 0; owns leaf(u); }
resource box(k: int32) { owns r(k); }
resource box2(k: int32) { owns box(k); }
resource bf(k: int32) { field t: int32; owns r(k); }
resource bn(k: int32) { field t: int32; owns c: bf(k); fact c.t == t; }
resource bb(k: int32) { field t: int32; owns box(k); }
'''
# container: (held clause, make, open, close, with-wrapper)
C={
 'r':('r(0)','','','',lambda b:b),
 'box':('box(0)','fold(box(0));','unfold(box(0));','fold(box(0));',lambda b:f'with (box(0)) {{ {b} }}'),
 'box2':('box2(0)','fold(box(0)); fold(box2(0));','unfold(box2(0)); unfold(box(0));','fold(box(0)); fold(box2(0));',lambda b:f'with (box2(0)) {{ with (box(0)) {{ {b} }} }}'),
 'bf':('b: bf(0)','let b = fold(bf(0), { t: 0 });','unfold(b);','fold(b);',lambda b:f'with (b) {{ {b} }}'),
 'bb':('b: bb(0)','fold(box(0)); let b = fold(bb(0), { t: 0 });','unfold(b); unfold(box(0));','fold(box(0)); fold(b);',lambda b:f'with (b) {{ with (box(0)) {{ {b} }} }}'),
 'bn':('b: bn(0)','let c0 = fold(bf(0), { t: 0 }); let b = fold(bn(0), { t: 0, c: c0 });','let { c: c@ } = unfold(b); unfold(c@);','fold(c@); fold(b);',None),
}
SW='let { q: p@ } = unfold(r(0)); let { u: v@ } = unfold(sp(0)); unfold(leaf(p@)); fold(r(0)); fold(leaf(p@)); fold(sp(0));'
SWW='with (r(0)) { with (sp(0)) { } } '+SW
n=[0]
def fresh(s):
    n[0]+=1; return s.replace('@',str(n[0]))
EV={ # name: (C text, proof(do, clause))
 'none':('',lambda do,cl,w: do),
 'after_call':('other(o);',lambda do,cl,w: do+' step(other);'),
 'before_call':('other(o);',lambda do,cl,w: 'step(other); '+do),
 'arm':('if (cc) { *o = 1; } else { *o = 2; }',lambda do,cl,w: f'branch ensuring {{ owns {cl}; owns sp(0); owns *o; }} {{ true => {{ {do} step(); }} false => {{ step(); }} }}'),
 'arm_other':('if (cc) { *o = 1; } else { *o = 2; }',lambda do,cl,w: f'branch ensuring {{ owns sp(0); owns *o; owns {cl}; }} {{ true => {{ step(); }} false => {{ step(); {do} }} }}'),
 'botharms':('if (cc) { *o = 1; } else { *o = 2; }',lambda do,cl,w: f'branch ensuring {{ owns {cl}; owns sp(0); owns *o; }} {{ true => {{ step(); {do} }} false => {{ step(); {fresh(do.replace("@@","@")) } }} }}'),
 'then_arm':('if (cc) { *o = 1; } else { *o = 2; }',lambda do,cl,w: do+f' branch ensuring {{ owns {cl}; owns sp(0); owns *o; }} {{ true => {{ step(); }} false => {{ step(); }} }}'),
 'loop':('while (i < 1) { i = i + 1; }',lambda do,cl,w: f'loop {{ decreases 1 - i; invariant 0 <= i; owns {cl}; owns sp(0); initialize by {{ close(); }} maintain by {{ {do} step(); close(); }} }}'),
 'then_loop':('while (i < 1) { i = i + 1; }',lambda do,cl,w: do+f' loop {{ decreases 1 - i; invariant 0 <= i; owns {cl}; owns sp(0); initialize by {{ close(); }} maintain by {{ step(); close(); }} }}'),
}
for cn,(cl,mk,op,clo,wr) in C.items():
  if cl=='r(0)': wr=lambda b:b
  ops={'unf':lambda: fresh(op)+' '+fresh(SW)+' '+None if False else None}
  def unf():
    n[0]+=1; k=str(n[0]); return op.replace('@',k)+' '+SW.replace('@',k)+' '+clo.replace('@',k)
  def wit():
    return wr(fresh(SW)) if wr else None
  def twice(): return unf()+' '+(unf())+' '+unf()
  for on,o in (('unf',unf),('with',wit),('three',twice)):
    if cn=='r' and on=='with': continue
    if o() is None: continue
    for en,(ct,pf) in EV.items():
      if en=='botharms':
        body=f'branch ensuring {{ owns {cl}; owns sp(0); owns *o; }} {{ true => {{ step(); {o()} }} false => {{ step(); {o()} }} }}'
      else: body=pf(o(),cl,None)
      fin=op.replace('@','z')+' let { q: z } = unfold(r(0)); unfold(leaf(z));'
      ca=f'int f(int *x, int *y, int *o, int cc) {{ int i; *x = 1; *y = 2; i = 0; {ct} return 0; }}'
      src='void other(int *o) { *o = 1; }\n'+ca
      def out(sfx,claim):
        nm=f'{cn}_{on}_{en}'
        open(nm+f'_{sfx}.c','w').write(src)
        open(nm+f'_{sfx}.click','w').write(f'verifying "{nm}_{sfx}.c";\n{RS}void other(int32* o) {{ owns *o; }} by {{ step_until(function.exit); close(); }}\nint32 f(int32* x, int32* y, int32* o, int32 cc) {{ consumes *x; consumes *y; owns *o; ensures result == 0; }} by {{ step(); step(); step(); step(); fold(leaf(x)); fold(r(0)); {mk} fold(leaf(y)); fold(sp(0)); {body} {fin} {claim} step_until(function.exit); close(); }}')
      out('F','have z[0] == 1 by close();'); out('T',''); out('K','have z[0] == 2 by close();')
