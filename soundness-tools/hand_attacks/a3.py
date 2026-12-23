S='step_until(function.exit); close();'
ST='static int dec(int *p) { *p = *p - 1; return *p; } static int w7(int *x, int r) { *x = 7; return r; } static int tst(int *x, int i) { *x = 7; return i < 2; }'
SP='struct H { int* p; }; '
def L(inv): return 'int32 f() { ensures @; } by { step_until(loop(0).entry); loop { '+inv+' invariant 0 <= i and i <= 2; decreases 2 - i; } '+S+' }'
# x written only by the condition. cond true twice then false => x==7 after the first test
V=[('c1','while (tst(&x, i)) { i++; }'),('c2','while ((x = 7) && i < 2) { i++; }'),('c3','while (i < 2 && (x = 7)) { i++; }'),('c4','while (*p = 7, i < 2) { i++; }'),('c5','while (tst(p, i)) { i++; }'),('c6','while (tst(h.p, i)) { i++; }'),('c7','while ((*p = 7) && i < 2) { i++; }'),('c8','for (; tst(&x, i); i++) { }'),('c9','do { i++; } while (tst(&x, i));'),('ca','for (; i < 2; i++, *p = 7) { }'),('cb','for (; i < 2; i += w7(&x, 1)) { }'),('cc','for (; i < 2; i++, w7(h.p, 1)) { }'),('cd','do { i++; if (i == 1) continue; } while (tst(h.p, i));'),('ce','for (; i < 2; *h.p = 7, i++) { if (i == 0) continue; }'),('cf','while (1) { if (!tst(h.p, i)) break; i++; }'),('cg','while (i < 2 ? (x = 7) : 0) { i++; }')]
for nm,l in V:
    c=ST+' '+SP+'int f(void) { int i = 0; int x = 1; int *p = &x; struct H h; h.p = &x; '+l+' return x; }'
    P=' invariant p == &x; invariant h.p == &x;'
    T(nm,c,L(P),[('F1','result == 1'),('T7','result == 7')])
    T(nm+'i',c,L('invariant x == 1;'+P),[('F1','result == 1')])
    T(nm+'j',c,L('invariant i == 0 implies x == 1; invariant i > 0 implies x == 7;'+P),[('F1','result == 1'),('T7','result == 7')])
