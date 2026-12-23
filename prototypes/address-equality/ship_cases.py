# name: (kind, row, c, click, entry, flags)
C={}
def c(n,kind,row,src,side,entry="",flags=""): C[n]=(kind,row,src,side,entry,flags)
REL='#include <stdlib.h>\nvoid release(int *p) { free(p); }\n'
RELS='void release(int32* p) { consumes allocation(p, 4); consumes p[0..1]; }\n'
c("callee_frees","F","86",REL+"int f(void) { int *p = malloc(4); if (p == 0) return 0; *p = 1; release(p); int *q = malloc(4); if (q == 0) return 0; int r = p == q; free(q); return r; }",RELS+"int32 f() { ensures result == 0; }","f")
c("callee_frees_word","F","8",REL+"int f(void) { int *p = malloc(4); if (p == 0) return 0; *p = 1; unsigned long a = (unsigned long)p; release(p); int *q = malloc(4); if (q == 0) return 0; int r = a == (unsigned long)q; free(q); return r; }",RELS+"int32 f() { ensures result == 0; }","f")
c("word_plus_offset","F","8","int f(unsigned long k) { int x = 1; int y = 2; unsigned long a = (unsigned long)&x; unsigned long b = (unsigned long)&y; return a + k == b; }","int32 f(uint64 k) { ensures result == 0; }")
c("word_plus_4096","F","8","int f(void) { int x[2]; int y[2]; x[0] = 1; y[0] = 2; unsigned long a = (unsigned long)x + 8; unsigned long b = (unsigned long)y; return a == b; }","int32 f() { ensures result == 0; }")
c("word_minus_4","F","8","int f(void) { int x[2]; int y[2]; x[0] = 1; y[0] = 2; unsigned long a = (unsigned long)x - 8; unsigned long b = (unsigned long)y; return a == b; }","int32 f() { ensures result == 0; }")
c("word_minus_8b","F","8","int f(void) { int x[2]; int y[2]; x[0] = 1; y[0] = 2; unsigned long a = (unsigned long)x; unsigned long b = (unsigned long)y + 8; return a == b; }","int32 f() { ensures result == 0; }")
c("word_null_offset","F","35","int f(unsigned long k) { int x = 1; unsigned long a = (unsigned long)&x; return a + k == 0; }","int32 f(uint64 k) { ensures result == 0; }")
c("t_live_words","T","","int f(void) { int x = 1; int y = 2; return (unsigned long)&x == (unsigned long)&y; }","int32 f() { ensures result == 0; }","f")
c("t_live_words_inner","T","","int f(void) { int x[4]; int y[4]; x[0] = 1; y[0] = 1; return (unsigned long)(x + 3) == (unsigned long)(y + 1); }","int32 f() { ensures result == 0; }","f")
c("t_word_null","T","","int f(void) { int x = 1; return (unsigned long)&x == 0; }","int32 f() { ensures result == 0; }","f")
c("t_fnptr","T","","int a(int x) { return x; }\nint b(int x) { return x + 1; }\nint f(void) { int (*p)(int) = a; int (*q)(int) = b; return p == q; }","int32 a(int32 x) { ensures result == x; }\nint32 b(int32 x) { requires x < 100; ensures result == x + 1; }\nint32 f() { ensures result == 0; }","f")
R="ensures result == 0;"
c("r130_null","F","130","int *k(void) { int x = 1; int *p = &x; return p; }\nint f(void) { return k() != 0; }","int32* k() { ensures result != 0; }\nint32 f() { ensures result == 1; }","f")
c("r130_new_local","F","130","int *k(void) { int x = 1; int *p = &x; return p; }\nint f(void) { int y = 2; int *q = k(); return q == &y; }","int32* k() { ensures result != 0; }\nint32 f() { ensures result == 0; }","f")
c("r130_param","F","130","int same(int *p) { int y = 2; return p == &y; }","int32 same(int32* p) { ensures result == 0; }")
c("r136_same","F","136","static int same(int *p, int *q) { return ((unsigned long)p == (unsigned long)q) == (p == q); }\nint f(void) { int x = 1; int y = 2; return same(&x + 1, &y); }","int32 same(int32* p, int32* q) { ensures result == 1; }\nint32 f() { ensures result == 1; }","f")
c("t136_same","T","136","static int same(int *p, int *q) { return ((unsigned long)p == (unsigned long)q) == (p == q); }\nint f(void) { int x = 1; int y = 2; return same(&x, &y); }","int32 same(int32* p, int32* q) { ensures result == 1; }\nint32 f() { ensures result == 1; }","f")
G="int g[8]; int h[8];\n"
c("r35_global_words","F","35",G+"int f(void) { return 0; }","int32 f() { requires address(g + 8) == address(h); ensures result == 1; }")
c("r35_with_address","F","35",G+"int f(void) { return 0; }","int32 f() { requires address(g + 8) == address(h); ensures with_address(g, address(h)) == h; }")
c("r35_null_any","F","35",G+"int f(uint64_t k) { return 0; }".replace("uint64_t","unsigned long"),"int32 f(uint64 k) { ensures address(g + k) != 0u64; }")
c("t35_null3","T","35",G+"int f(void) { return 0; }","int32 f() { ensures address(g + 3) != 0u64; }")
c("t35_inner","T","35",G+"int f(void) { return 0; }","int32 f() { ensures &g[7] != &h[0]; }")
c("r35_words_any","F","35",G+"int f(unsigned long k) { return 0; }","int32 f(uint64 k) { ensures address(g + k) != address(h); }")
c("r51_small","F","51","int f(void) { return 0; }",'''int32 f() { ensures result == 0; }
theorem dom(p: uint8*, q: uint8*) { requires p != 0 and q != 0; requires same_allocation(p, q); ensures defined(q - p) by { close(); } }
theorem small(p: uint8*, k: uint64) { requires p != 0; requires p + k != 0; ensures k <= 9223372036854775807u64 by { have same_allocation(p, p + k) by { close(); } have p != 0 and p + k != 0 by { close(); } apply(dom(p, p + k)); close(); } }''')
import os
c("r35_absurd","F","35","int f(void) { return 0; }",open(os.path.dirname(os.path.abspath(__file__))+"/absurd_word.click").read()+"\nint32 f() { ensures result == 0; }")
