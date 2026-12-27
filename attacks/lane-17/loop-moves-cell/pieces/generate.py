"""gen.py SEED COUNT DIR: a loop head owns buf(h), p[0..4] and cell(q); each pass runs random operations
that split the range. The generator tracks who owns each cell. X_: a cell is gone at the back edge. T_: none is."""
import random,sys,os
seed,N,D=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; R=random.Random(seed); os.makedirs(D,exist_ok=True)
H='''verifying "%s.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource two(p: int32*) { owns p[0..2]; }
resource box(p: int32*) { owns cell(p); owns p[1..2]; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
extern void reset(struct s* h, int32* p) { requires h->d == p; owns buf(h); produces *p; }
extern void wrap(int32* p) { consumes *p; produces cell(p); }
extern void wrap2(int32* p) { consumes p[0..2]; produces two(p); }
extern void unwrap(int32* p) { consumes cell(p); produces *p; }
extern void unwrap2(int32* p) { consumes two(p); produces p[0..2]; }
extern void mkbox(int32* p) { consumes cell(p); consumes p[1..2]; produces box(p); }
extern void use(int32* p, int32 a, int32 b) { requires 0 <= a and a <= b; owns p[a..b]; }
extern void part(int32* p, int32 n) { requires 0 <= n and n <= 4; consumes p[0..4]; produces p[0..n]; produces p[n..4]; }
extern void take(int32* p) { consumes *p; }
'''
EC='''struct s { int *d; int n; };
void swallow(struct s *h, int *p); void reset(struct s *h, int *p); void wrap(int *p); void wrap2(int *p); void unwrap(int *p);
void unwrap2(int *p); void mkbox(int *p); void use(int *p, int a, int b); void part(int *p, int n); void take(int *p);
'''
A=lambda i:f'p + {i}' if i else 'p'
def prog():
    st={i:'raw' for i in range(4)}   # raw | cell | two:i | box:i | h | gone
    held=None; c=[]; pr=['step();']
    def do(s): c.append(s+';'); pr.append('step();')
    for _ in range(R.randint(1,5)):
        raw=[i for i in st if st[i]=='raw']; k=R.choice(['sw','reset','wrap','wrap','fold','unfold','w2','uw','box','use','usen','write','part','take'])
        if k=='sw' and raw: i=R.choice(raw); do(f'swallow(h, {A(i)})'); 
        if k=='sw' and raw:
            for j in st:
                if st[j]=='h': st[j]='gone'
            st[i]='h'
        elif k=='reset' and 'h' in st.values(): i=[j for j in st if st[j]=='h'][0]; do(f'reset(h, {A(i)})'); st[i]='raw'
        elif k=='wrap' and raw: i=R.choice(raw); do(f'wrap({A(i)})'); st[i]='cell'
        elif k=='fold' and raw: i=R.choice(raw); pr.append(f'fold(cell({A(i)}));'); st[i]='cell'
        elif k=='unfold' and 'cell' in st.values(): i=R.choice([j for j in st if st[j]=='cell']); pr.append(f'unfold(cell({A(i)}));'); st[i]='raw'
        elif k=='uw' and 'cell' in st.values(): i=R.choice([j for j in st if st[j]=='cell']); do(f'unwrap({A(i)})'); st[i]='raw'
        elif k=='w2':
            w=[i for i in range(3) if st[i]==st[i+1]=='raw']
            if w: i=R.choice(w); do(f'wrap2({A(i)})'); st[i]=st[i+1]='two'
        elif k=='box':
            w=[i for i in range(3) if st[i]=='cell' and st[i+1]=='raw']
            if w: i=R.choice(w); do(f'mkbox({A(i)})'); st[i]=st[i+1]='box'
        elif k=='use' and raw:
            i=R.choice(raw); j=i
            while j<4 and st[j]=='raw' and R.random()<.8: j+=1
            do(f'use(p, {i}, {j})')
        elif k in('part',) and len(raw)==4: do(f'part(p, {R.choice(["n","n","2","0"])})')
        elif k=='usen' and len(raw)==4: do('use(p, 0, n)')
        elif k=='write' and raw: do(f'p[{R.choice(raw)}] = i')
        elif k=='take' and raw and R.random()<.4: i=R.choice(raw); do(f'take({A(i)})'); st[i]='gone'
    # give everything back that can be given, often
    if R.random()<.6:
        for i in st:
            if st[i]=='cell' and R.random()<.8: pr.append(f'unfold(cell({A(i)}));'); st[i]='raw'
            if st[i]=='h' and R.random()<.5: do(f'reset(h, {A(i)})'); st[i]='raw'
    bad=any(v in('h','gone') for v in st.values())
    return bad,st,c,pr
n=0
while n<N:
    bad,st,c,pr=prog()
    if not c: continue
    clean=all(v=='raw' for v in st.values())
    f=f"{'X' if bad else 'T' if clean else 'U'}_{seed}_{n}"; n+=1
    ex=R.choice(['','owns cell(q); ']); req='requires 0 <= n and n <= 4; '
    open(f'{D}/{f}.c','w').write(EC+f"int f(struct s *h, int *p, int *q, int n) {{ int i = 0; while (i < 2) {{ i = i + 1; {' '.join(c)} }} return 0; }}\n")
    open(f'{D}/{f}.click','w').write(H%f+f"int32 f(struct s* h, int32* p, int32* q, int32 n) {{ requires aligned(h, 8); {req}{ex}owns buf(h); owns p[0..4]; ensures 0 == 0; }} by {{ step(); step(); loop {{ decreases 2 - i; invariant 0 <= i and i <= 2; maintain by {{ {' '.join(pr)} }} }} step_until(function.exit); close(); }}\n")
