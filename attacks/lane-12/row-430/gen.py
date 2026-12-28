import os
V={ # body, tactics, truth
'none':('k = k + 0;','step(); ',1),
'scr':('int *t = mk(); drop(t);','step(); let { h: t0 } = step(mk, {}); step(); step(drop, { h: t0 }); ',1),
'touch':('touch(b);','step(touch, { h: h }); ',0),
'touchscr':('touch(b); int *t = mk(); drop(t);','step(touch, { h: h }); step(); let { h: t0 } = step(mk, {}); step(); step(drop, { h: t0 }); ',0),
'keep':('keep(b); int *t = mk(); drop(t);','step(keep, { h: h }); step(); let { h: t0 } = step(mk, {}); step(); step(drop, { h: t0 }); ',1),
'renew':('drop(b->cell); b->cell = mk();','let { in: i0 } = unfold(h); step(drop, { h: i0 }); let { h: t0 } = step(mk, {}); step(); let h = fold(holder(b), { c: b->cell, w: t0.v, in: t0 }); ',0),
'renewby':('int *t = mk(); drop(b->cell); b->cell = t;','step(); let { h: t0 } = step(mk, {}); step(); let { in: i0 } = unfold(h); step(drop, { h: i0 }); step(); let h = fold(holder(b), { c: b->cell, w: t0.v, in: t0 }); ',0),
}
truth=open('truth','w')
for v,(b,t,tr) in V.items():
  for inv in ('','cell','mod'):
    if inv and not tr: continue
    for loop in (1,0):
      if inv and not loop: continue
      for u in ('p','cell'):
        N=f'{v}{inv}_{u}_{loop}'; os.makedirs(N,exist_ok=True)
        body=f'while (k > 0) {{ {b} k = k - 1; }}' if loop else b
        open(N+'/t.c','w').write(f'''struct box {{ int *cell; }};
int *mk(void);
void drop(int *n);
void touch(struct box *b);
void keep(struct box *b);
int f(struct box *b, int k) {{
    int u = 0; int *p = b->cell;
    {body}
    u = {'p' if u=='p' else 'b->cell'} == 0;
    return 0;
}}
''')
        iv={'':'','cell':' invariant h.c == p;','mod':' invariant h.c == old(h.c);'}[inv]
        lp=f'step_until(loop(0).entry);\n    loop {{ decreases k; owns h: holder(b);{iv} maintain by {{ {t}step_until(loop.back_edge); }} }}' if loop else 'step(); step(); step(); step(); '+t
        open(N+'/a.click','w').write(f'''verifying "t.c";
resource blk(q: int32*) {{ field v: int32; owns q[0..1]; owns allocation(q, 4); fact q != 0; }}
resource holder(b: struct box*) {{ field c: int32*; field w: int32; owns b->cell; fact b->cell == c; owns in: blk(b->cell); fact in.v == w; }}
extern int32* mk() {{ produces h: blk(result); }}
extern void drop(int32* n) {{ consumes h: blk(n); }}
extern void touch(struct box* b) {{ owns h: holder(b); }}
extern void keep(struct box* b) {{ owns h: holder(b); ensures h.c == old(h.c); }}
int32 f(struct box* b, int32 k) {{ owns h: holder(b); ensures 0 == 0; }} by {{
    {lp}
    step_until(function.exit);
    close();
}}
''')
        truth.write(f'{N} {1 if u=="cell" else tr} loop{loop} {v}{inv} {u}\n')
for a in ('rev0_o','rev0_g','rev1_o','rev1_g'): truth.write(f'{a} 1 list {a[:4]} {a[5]}\n')
