"""Cases added after the option table: rows 35, 51, 130 and 136, addresses that
integer arithmetic moves, and attacks on which objects count as live.
Same tuple as cases.py. `python3 ship_cases.py CLICK_BINARY` prints verdicts.
"""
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
Z="int32 f() { ensures result == 0; }"; I="#include <stdlib.h>\n"
S="struct s { int a[2]; };\nstruct s mk(int x) { struct s v; v.a[0] = x; v.a[1] = x; return v; }\n"
SK="struct s mk(int32 x) { ensures result.a[0] == x; }\n"
c("temp_words","F","74",S+"int f(void) { unsigned long a = (unsigned long)mk(1).a; unsigned long b = (unsigned long)mk(2).a; return a == b; }",SK+Z)
c("complit_words","F","74","int f(void) { unsigned long a = 0; unsigned long b = 1; if (1) { int *p = (int[2]){1, 2}; a = (unsigned long)p; } if (1) { int *q = (int[2]){3, 4}; b = (unsigned long)q; } return a == b; }",Z)
c("resource_free","F","86",I+"void drop(int *p) { free(p); }\nint g(int *p) { unsigned long a = (unsigned long)p; drop(p); int *q = malloc(4); if (q == 0) return 0; int r = a == (unsigned long)q; free(q); return r; }","resource bag(p: int32*) { owns allocation(p, 4); owns p[0..1]; }\nvoid drop(int32* p) { consumes bag(p); } by { unfold(bag(p)); step_until(function.exit); }\nint32 g(int32* p) { consumes bag(p); ensures result == 0; }")
c("made_then_dropped","F","86",I+"int *make(void);\nvoid drop(int *p) { free(p); }\nint g(void) { int *p = make(); unsigned long a = (unsigned long)p; drop(p); int *q = make(); int r = a == (unsigned long)q; drop(q); return r; }","resource bag(p: int32*) { owns allocation(p, 4); owns p[0..1]; }\nextern int32* make() { allocates(result, 4); produces result[0..1]; ensures result != 0; }\nvoid drop(int32* p) { consumes allocation(p, 4); consumes p[0..1]; }\nint32 g() { ensures result == 0; }")
c("t_two_made","T","86",I+"int *make(void);\nvoid drop(int *p) { free(p); }\nint g(void) { int *p = make(); int *q = make(); int r = p == q; drop(p); drop(q); return r; }","extern int32* make() { allocates(result, 4); produces result[0..1]; ensures result != 0; }\nvoid drop(int32* p) { consumes allocation(p, 4); consumes p[0..1]; }\nint32 g() { ensures result == 0; }")
c("t_global_param","T","34","int gl;\nint f(int *p) { return p == &gl; }","int32 f(int32* p) { owns *p; owns gl; ensures result == 0; }")
c("extern_free","F","86",I+"void drop(int *p);\nint f(void) { int *p = malloc(4); if (p == 0) return 0; *p = 1; unsigned long a = (unsigned long)p; drop(p); int *q = malloc(4); if (q == 0) return 0; int r = a == (unsigned long)q; free(q); return r; }","extern void drop(int32* p) { consumes allocation(p, 4); consumes p[0..1]; }\n"+Z)
c("realloc_old","F","86",I+"int f(void) { int *p = malloc(4); if (p == 0) return 0; unsigned long a = (unsigned long)p; int *q = realloc(p, 8); if (q == 0) { free(p); return 0; } int r = a == (unsigned long)q; free(q); return r; }",Z)
c("realloc_third","F","86",I+"int f(void) { int *p = malloc(4); if (p == 0) return 0; unsigned long a = (unsigned long)p; int *q = realloc(p, 800); if (q == 0) { free(p); return 0; } int *z = malloc(4); if (z == 0) { free(q); return 0; } int r = a == (unsigned long)z; free(q); free(z); return r; }",Z)
c("extern_ptr","F","86",I+"int *old(void);\nint f(void) { int *p = old(); int *q = malloc(4); if (q == 0) return 0; int r = p == q; free(q); return r; }","extern int32* old() { ensures result != 0; }\n"+Z)
c("loop_words","F","74",I+"int f(int n) { unsigned long a = 0; int r = 0; for (int i = 0; i < n; i++) { int *q = malloc(4); if (q == 0) return 0; if (a == (unsigned long)q) r = 1; a = (unsigned long)q; free(q); } return r; }","int32 f(int32 n) { ensures result == 0; } by { step_until(loop(0).entry); loop { invariant r == 0; } step_until(function.exit); }")
c("vla_end","F","8","int f(int n) { int x[n]; int y[n]; return (unsigned long)(x + n) == (unsigned long)y; }","int32 f(int32 n) { requires 0 < n and n < 10; ensures result == 0; }")
c("held_end","F","8","int f(int *p, int n) { int y = 1; return (unsigned long)(p + n) == (unsigned long)&y; }","int32 f(int32* p, int32 n) { requires 0 < n and n < 10; views p[0..n]; ensures result == 0; }")
c("held_end_ptr","F","34","int f(int *p, int n) { int y = 1; return (p + n) == &y; }","int32 f(int32* p, int32 n) { requires 0 < n and n < 10; views p[0..n]; ensures result == 0; }")
c("held_empty","F","34","int f(int *p, int n) { int y = 1; return p == &y; }","int32 f(int32* p, int32 n) { requires 0 <= n and n < 10; views p[0..n]; ensures result == 0; }")
c("t_held_n","T","34","int f(int *p, int n) { int y = 1; return p == &y; }","int32 f(int32* p, int32 n) { requires 0 < n and n < 10; views p[0..n]; ensures result == 0; }")
c("t_held_i","T","34","int f(int *p, int n, int i) { int y = 1; return p + i == &y; }","int32 f(int32* p, int32 n, int32 i) { requires 0 <= i and i < n and n < 10; views p[0..n]; ensures result == 0; }")
c("t_field","T","34","struct n { struct n *next; int v; };\nint f(struct n *p) { struct n h; h.v = 0; h.next = 0; return p == &h; }","int32 f(struct n* p) { views *p; ensures result == 0; }")

if __name__ == "__main__":
    import subprocess, sys, tempfile
    for name, (kind, row, source, sidecar, _, _) in C.items():
        with tempfile.TemporaryDirectory() as work:
            open(f"{work}/x.c", "w").write(source + "\n")
            open(f"{work}/x.click", "w").write(f'verifying "x.c";\n{sidecar}\n')
            run = subprocess.run([os.path.abspath(sys.argv[1]), "verify", f"{work}/x.click"],
                                 capture_output=True, text=True, timeout=60)
            print(f"{name:24}{kind:3}{row:5}{'ok' if run.returncode == 0 else 'no'}")
