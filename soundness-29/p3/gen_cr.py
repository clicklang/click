exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7705'
D='struct s { int a; int b; };\nvoid put(int *p);\nvoid wr(int *p, int n);\n'
KX='extern void put(int32* p) { owns p[0..1]; ensures *p == 7; }\nextern void wr(int32* p, int32 n) { requires n >= 0; owns p[0..n]; }\n'
def c(n,t,b,cl,sig='int *p',ks='int32* p',ret='int',by=''): cfd(O,'%s_%s'%(t,n),D+'%s f(%s) { %s }\n'%(ret,sig,b),KX+'%s f(%s) { %s }%s\n'%({'int':'int32'}.get(ret,ret),ks,cl,by))
S2=[('v0v1','views p[0..5]; views p[1..9];'),('v1v0','views p[1..9]; views p[0..5];'),('v2v0','views p[2..4]; views p[0..9];'),('v0v2','views p[0..9]; views p[2..4];'),('adj','views p[0..4]; views p[4..9];'),('adjr','views p[4..9]; views p[0..4];'),('gap','views p[0..2]; views p[5..9]; views p[1..7];'),('gapb','views p[1..7]; views p[0..2]; views p[5..9];'),('three','views p[3..6]; views p[0..9]; views p[2..5];')]
for n,cl in S2:
    for i in (0,1,3,5,6):
        try_in=any(a<=i<b for a,b in [tuple(map(int,x.split(']')[0].split('[')[1].split('..'))) for x in cl.split(';') if '[' in x])
        if not try_in: continue
        c('%s_r%d'%(n,i),'T','return p[%d];'%i,cl+' requires p[%d] == 5; ensures result == 5;'%i)
        c('%s_f%d'%(n,i),'F','return p[%d];'%i,cl+' requires p[%d] == 5; ensures result == 5;'%(i+1 if i+1<9 and n not in('gap','gapb','adj','adjr','v2v0','three') else (i+1)%5+0)) if n in('v0v1','v1v0','v0v2') else None
        c('%s_o%d'%(n,i),'T','return p[%d];'%i,cl+' ensures result == old(p[%d]);'%i)
# overlapping seeds then writes: owns and views, adjacent owns
W=[('a','owns p[0..4]; owns p[4..9];'),('ar','owns p[4..9]; owns p[0..4];'),('ab','owns p[0..1]; owns p[1..9];')]
for n,cl in W:
    for i,j in ((0,4),(4,0),(3,4),(4,3),(1,0),(0,8)):
        c('w%s_%d%d_t'%(n,i,j),'T','p[%d] = 7; return p[%d];'%(i,j),cl+' ensures result == old(p[%d]);'%j); c('w%s_%d%d_f'%(n,i,j),'F','p[%d] = 7; return p[%d];'%(i,i),cl+' ensures result == old(p[%d]);'%i); c('w%s_%d%d_g'%(n,i,j),'F','p[%d] = 7; return p[%d];'%(i,j),cl+' ensures result == 7;')
    c('w%s_put'%n,'F','put(p + 4); return p[4];',cl+' ensures result == old(p[4]);') if n!='ab' else None; c('w%s_put2'%n,'T','put(p + 4); return p[0];',cl+' ensures result == old(p[0]);'); c('w%s_wr'%n,'F','wr(p + 4, 2); return p[5];',cl+' ensures result == old(p[5]);'); c('w%s_wrt'%n,'T','wr(p + 4, 2); return p[7];',cl+' ensures result == old(p[7]);'); c('w%s_wrt0'%n,'T','wr(p + 4, 2); return p[3];',cl+' ensures result == old(p[3]);')
# symbolic offset, pointer with stem, other widths, negative bases
c('sym_r','T','return p[i + 1];','requires 0 <= i and i < 100; views p[i..i + 5]; views p[i + 1..i + 9]; requires p[i + 1] == 5; ensures result == 5;','int *p, int i','int32* p, int32 i'); c('sym_f','F','return p[i + 1];','requires 0 <= i and i < 100; views p[i..i + 5]; views p[i + 1..i + 9]; requires p[i] == 5; ensures result == 5;','int *p, int i','int32* p, int32 i'); c('sym_o','T','return p[i + 6];','requires 0 <= i and i < 100; views p[i..i + 5]; views p[i + 1..i + 9]; requires p[i + 6] == 5; ensures result == 5;','int *p, int i','int32* p, int32 i'); c('q_f','F','return q[1];','requires q == p + 1; views p[0..5]; views q[0..5]; requires p[1] == 5; ensures result == 5;','int *p, int *q','int32* p, int32* q'); c('q_t','T','return q[1];','requires q == p + 1; views p[0..5]; views q[0..5]; requires p[2] == 5; ensures result == 5;','int *p, int *q','int32* p, int32* q')
for ty,k in (('unsigned char','uint8'),('short','int16'),('long','int64')):
    c('ty_%s_t'%k,'T','return p[3];','views p[0..5]; views p[2..9]; requires p[3] == 5; ensures result == 5;',ty+' *p',ty.replace('unsigned char','uint8')+'* p' if 0 else k+'* p'); c('ty_%s_f'%k,'F','return p[3];','views p[0..5]; views p[2..9]; requires p[2] == 5; ensures result == 5;',ty+' *p',k+'* p')
# big
for lab,cl in (('b1','views p[1..10000000];'),('b2','views p[0..1000]; views p[1..10000000];'),('b3','views p[0..1000000000]; views p[1000000000..2000000000];'),('b4','views p[1000000000..2000000000]; views p[0..1000000000];'),('b5','views p[0..536870912]; views p[536870912..1073741824];'),('b6','views p[0..2147483647]; views p[1..2147483647];')):
    c(lab+'_t','T','return p[5];',cl+' requires p[5] == 5; ensures result == 5;'); c(lab+'_f','F','return p[5];',cl+' requires p[4] == 5; ensures result == 5;'); c(lab+'_x','F','return p[0];',cl.replace('p[0..','p[0..')+' ensures result == 5;')
# struct cells
c('st_t','T','return p[2].b;','views p[0..3]; views p[1..5]; requires p[2].b == 5; ensures result == 5;','struct s *p','struct s* p'); c('st_f','F','return p[2].b;','views p[0..3]; views p[1..5]; requires p[2].a == 5; ensures result == 5;','struct s *p','struct s* p'); c('st_f2','F','return p[2].b;','views p[0..3]; views p[1..5]; requires p[1].b == 5; ensures result == 5;','struct s *p','struct s* p')
