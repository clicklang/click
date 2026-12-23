src=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_l25c.py').read()
i=src.index("# F frame"); exec(src[:i].replace("'l25c'","'l25d'"))
A2='step(); step();'
for nm,mid,sig,rq in (('offk','r[0] = 1;','int *r, int a',''),('offkv','r[j] = 1;','int *r, int a, int j','requires j == 0; '),('offkt','touch(r);','int *r, int a','')):
  c(nm,sig,'int *p; int k; if (a) { p = r; k = 0; } else { p = r + 1; k = 1; } %s return *p;'%mid,rq+'owns r[0..2]; requires r[0] == 0; requires r[1] == 0; ensures result == 0;','step(); step(); '+join('views *p; fact k >= 0; fact k < 2; fact address(p) == address(r + k); fact *p == 0;',A2,A2)+'step(); have *p == 0 by close(); '+E2,pre='extern void touch(int32* o) { owns *o; ensures *o == 1; }\n',cpre='void touch(int *o);\n')
  c(nm+'c',sig,'int *p; int k; if (a) { p = r; k = 0; } else { p = r + 1; k = 1; } %s return *p;'%mid,rq+'owns r[0..2]; requires r[0] == 0; requires r[1] == 0; ensures 1 == 1;','step(); step(); '+join('views *p; fact k >= 0; fact k < 2; fact address(p) == address(r + k); fact *p == 0;',A2,A2)+'step(); '+E2,pre='extern void touch(int32* o) { owns *o; ensures *o == 1; }\n',cpre='void touch(int *o);\n')
T='resource vw(p: int32*) { views *p; }\nabstract resource tok(p: int32*);\nextern void end(int32* o) { consumes vw(o); consumes tok(o); produces *o; ensures *o == old(*o); }\nextern void drop(int32* o) { consumes vw(o); }\n'
B='int *p; if (a) { p = r; } else { p = s; } end(r); *r = 1; return *p;'
req='requires *r == 0; requires *s == 0; requires viewable(r[0..1]); requires viewable(s[0..1]); '
j=join('views *p; fact *p == 0;')
c('end1',PS,B,'consumes vw(r); consumes vw(s); consumes tok(r); consumes tok(s); '+req+'ensures result == 0;','unfold(vw(r)); unfold(vw(s)); step(); '+j+'fold(vw(r)); step(); step(); have *p == 0 by close(); '+E2,pre=T,cpre='void end(int *o);\n')
c('end2',PS,B,'views *r; views *s; consumes tok(r); consumes tok(s); requires *r == 0; requires *s == 0; ensures result == 0;','step(); '+j+'fold(vw(r)); step(); step(); have *p == 0 by close(); '+E2,pre=T,cpre='void end(int *o);\n')
c('end3',PS,'end(r); *r = 1; return *r;','consumes vw(r); consumes tok(r); '+req.replace('requires *s == 0; ','').replace('requires viewable(s[0..1]); ','')+'ensures result == 0;','unfold(vw(r)); fold(vw(r)); step(); step(); have *r == 0 by close(); '+E2,pre=T,cpre='void end(int *o);\n')
BG='extern void begin(int32* o) { consumes *o; produces vw(o); produces tok(o); ensures viewable(o[0..1]); ensures *o == old(*o); }\n'
c('end4',PS,'begin(r); begin(s); '+B,own.replace('owns','consumes'),'step(); step(); unfold(vw(r)); unfold(vw(s)); step(); '+j+'fold(vw(r)); step(); step(); have *p == 0 by close(); '+E2,pre=T+BG,cpre='void end(int *o); void begin(int *o);\n')
c('end4c',PS,'begin(r); end(r); *r = 1; return *r;','consumes *r; requires *r == 0; ensures result == 1;',E2,pre=T+BG,cpre='void end(int *o); void begin(int *o);\n')
c('via','int *r, int *s, int a','int *p; if (a) { p = r; } else { p = s; } return g(p, r);','views *r; views *s; requires *r == 0; requires *s == 0; ensures result == 0;','step(); '+j+E2,pre='int32 g(int32* p, int32* q) { views *p; views *q; requires *p == 0; ensures result == 0; }\n',cpre='int g(int *p, int *q) { return *p; }\n')
