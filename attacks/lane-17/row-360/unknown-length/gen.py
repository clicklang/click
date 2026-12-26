import itertools
# buf(p, n) opened by with; its bytes wiped; then read through some name / view / observe / other buffer.
P='''extern void wipe(uint8* q, uint64 n) { consumes q[0..n]; produces uninitialized(q[0..n]); }
extern int32 look(const uint8* q, uint64 n) { requires 1 <= n; views q[0..n]; }
extern int32 one(const uint8* q) { views q[0..1]; }
extern void fill(uint8* q, uint64 n) { consumes uninitialized(q[0..n]); produces q[0..n]; }
'''
C='void wipe(unsigned char *q, unsigned long n);\nint look(const unsigned char *q, unsigned long n);\nint one(const unsigned char *q);\nvoid fill(unsigned char *q, unsigned long n);\n'
defs={'len':('buf(p: uint8*, n: uint64) { owns p[0..n]; }','buf(p, n)',''),
      'fld':('buf(p: uint8*, n: uint64) { field t: int32; owns p[0..n]; }','v: buf(p, n)','v')}
reads={'idx':'r = p[0];','idxz':'r = z[0];','look':'r = look(p, n);','lookz':'r = look(z, n);','one':'r = one(z);','ptr':'r = pp[0][0];'}
opens={'with':'with ({r}) {{ {o} step(); step(); {l} step(); }}','withobs':'with ({r}) {{ {o} step(); observe({r}); step(); {l} step(); }}','nest':'with (outer(p, n)) {{ observe({r}); with ({r}) {{ step(); step(); {l} step(); }} }}','view':'with ({r}) {{ have viewable({r}) by {{ close(); }} step(); step(); {l} step(); }}'}
n=0
for d,(df,own,nm) in defs.items():
  for rk,rd in reads.items():
    for ok,op in opens.items():
      for wiped in ('p','other','none'):
        for bound in ('n','2'):
          if ok=='nest' and d=='fld': continue
          r=nm or 'buf(p, n)'
          ow=own if ok!='nest' else 'outer(p, n)'
          bad=wiped=='p'
          name=f"{'BAD' if bad else 'ok'}_{d}_{rk}_{ok}_{wiped}_{bound}"
          w={'p':'p','other':'y','none':None}[wiped]
          N='n' if bound=='n' else '2'
          body=f"int r = 0; {('wipe('+w+', n);') if w else 'r = 1;'} {rd} {('fill('+w+', n);') if w else 'r = 2;'} return r;"
          open(name+'.c','w').write(C+f"int f(unsigned char *p, unsigned char *z, unsigned char **pp, unsigned char *y, unsigned long n) {{ {body} }}\n")
          req='requires 1 <= n and n < 50;' if bound=='n' else 'requires n == 2;'
          outer='resource outer(p: uint8*, n: uint64) { owns buf(p, n); }\n' if ok=='nest' else ''
          pr=op.format(r=r,o='',l='')
          pr=pr.replace('{ step();','{ step(); step();',1) if False else pr
          open(name+'.click','w').write(f'resource {df}\n{outer}verifying "{name}.c";\n{P}int32 f(uint8* p, uint8* z, uint8** pp, uint8* y, uint64 n) {{ {req} requires z == p; views pp[0..1]; requires pp[0] == p; owns {ow}; owns y[0..n]; ensures result == result; }} by {{ step(); {pr} step_until(function.exit); close(); }}\n'); n+=1
print(n)
