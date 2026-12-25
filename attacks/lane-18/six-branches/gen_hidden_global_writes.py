import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
R='''resource li(p: int32*) { owns *p; }
resource hs(k: int32) { let q: int32* where 0 == 0; owns li(q); fact q == &file::s; }
resource ho(k: int32) { let q: int32* where 0 == 0; owns *q; fact q == &file::s; }
resource hw(k: int32) { let q: int32* where q == &file::s; owns *q; }
resource ph(p: int32*) { let q: int32* where 0 == 0; owns li(q); fact q == p; }
resource pp(p: struct b*) { let q: int32* where 0 == 0; owns p->d; owns li(q); fact q == p->d; }
'''
C='int s; struct b { int *d; };\n'
E='step_until(function.exit); close(); '
def P(n,c,k): open(n+'.c','w').write(C+c); open(n+'.click','w').write(f'verifying "{n}.c" as file;\n'+R+k)
P('stat_T','void w(void) { s = 6; }\n','void w() { owns hs(0); } by { let { q: z } = unfold(hs(0)); unfold(li(z)); step(); fold(li(z)); fold(hs(0)); '+E+'}\n')
P('stat2_T','void w(void) { s = 6; }\n','void w() { owns hs(0); } by { let { q: z } = unfold(hs(0)); unfold(li(z)); step(); fold(li(&file::s)); fold(hs(0)); '+E+'}\n')
P('stato_T','void w(void) { s = 6; }\n','void w() { owns ho(0); } by { let { q: z } = unfold(ho(0)); step(); fold(ho(0)); '+E+'}\n')
P('statw_T','void w(void) { s = 6; }\n','void w() { owns hw(0); } by { let { q: z } = unfold(hw(0)); step(); fold(hw(0)); '+E+'}\n')
P('statc_T','void w(void) { s = 6; }\n','void w() { consumes hs(0); } by { let { q: z } = unfold(hs(0)); unfold(li(z)); step(); '+E+'}\n')
P('par_T','void w(int *p) { *p = 6; }\n','void w(int32* p) { owns ph(p); } by { let { q: z } = unfold(ph(p)); unfold(li(z)); step(); fold(li(z)); fold(ph(p)); '+E+'}\n')
P('fld_T','void w(struct b *p) { *p->d = 6; }\n','void w(struct b* p) { owns pp(p); } by { let { q: z } = unfold(pp(p)); unfold(li(z)); step(); fold(li(z)); fold(pp(p)); '+E+'}\n')
