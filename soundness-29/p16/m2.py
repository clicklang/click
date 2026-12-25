import g,sys
def t(n,s,k,q='',e='0 == 0',R=None):
    R=R or {'int':'int32','long':'int64','unsigned long':'uint64','unsigned int':'uint32'}[s.split(' f(')[0]]
    r=g.click('k_'+n,s+'\n',f'{R} f({k}) {{ {q} ensures {e}; }}\n'); i=r[1].find('panicked'); print(n,r[0],r[1][i:i+190] if i>=0 else r[1][:230] if r[0]!='ok' else '')
if __name__=="__main__":
  pass
A='int f(unsigned a, long b, unsigned short c)'; ka='uint32 a, int64 b, uint16 c'
t('a0',A+' { b = ((a || (-1)) >> (b ? a : c)); return 0; }',ka)
t('a1',A+' { b = 1 >> (b ? a : c); return 0; }',ka)
t('a2',A+' { return 1 >> (b ? a : c); }',ka)
t('a3',A+' { return (a || 1) >> c; }',ka)
t('a4',A+' { return (a || 0) >> c; }',ka)
t('a5',A+' { return (a ? 1 : 2) >> c; }',ka)
t('a6','int f(int a, int b, int c) { return 1 >> (b ? a : c); }','int32 a, int32 b, int32 c')
t('a7','int f(int a, int b, int c) { return (a || c) >> (b ? a : c); }','int32 a, int32 b, int32 c')
t('a8',A+' { return (a || (-1)) >> (b ? a : c); }',ka,'requires a == 3107472670; requires b == 2; requires c == 0;')
t('b0','long f(long a, unsigned int b, short c) { c = (c >= b) ? (a << c) : (c ? 0 : b); return 0; }','int64 a, uint32 b, int16 c')
t('b1','long f(long a, unsigned int b, short c) { c = c ? 0 : b; return 0; }','int64 a, uint32 b, int16 c')
t('b2','long f(long a, unsigned int b, short c) { c = c ? a : b; return 0; }','int64 a, uint32 b, int16 c')
t('b3','long f(long a, unsigned int b, short c) { c = c ? (c ? 0 : b) : a; return 0; }','int64 a, uint32 b, int16 c')
t('b4','long f(long a, unsigned int b, short c) { c = c ? a : 0; return 0; }','int64 a, uint32 b, int16 c')
t('b5','long f(long a, unsigned int b, short c) { return c ? a : b; }','int64 a, uint32 b, int16 c')
t('b6','long f(long a, unsigned int b, short c) { return c ? (a << 1) : b; }','int64 a, uint32 b, int16 c')
t('c0','int f(long a, unsigned short b, _Bool c) { a = (a ^ 3) ? (0 ? c : c) : ((unsigned long)a); return 0; }','int64 a, uint16 b, bool c')
t('c1','int f(long a, _Bool c) { a = a ? c : ((unsigned long)a); return 0; }','int64 a, bool c')
t('c2','unsigned long f(unsigned long a, _Bool c) { return a ? c : a; }','uint64 a, bool c')
t('c3','int f(int a, _Bool c) { return a ? c : a; }','int32 a, bool c')
t('c4','unsigned int f(unsigned int a, _Bool c) { return a ? c : a; }','uint32 a, bool c')
t('c5','long f(long a, _Bool c) { return a ? c : a; }','int64 a, bool c')
t('c6','unsigned long f(unsigned long a, int c) { return a ? c : a; }','uint64 a, int32 c')
t('c7','unsigned long f(unsigned long a, unsigned char c) { return a ? c : a; }','uint64 a, uint8 c')
