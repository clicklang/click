# A struct array on the heap holds positions in its elements' arrays

The size is `n` structs, not spelled in the `int`s of `z`. The position is
bounded by the element index: `i < n`.

```c filename=run.c
#include <stdlib.h>
struct b { int x; int z[6]; int w; };
struct g { int h; int t[2][3]; struct b m[2]; };

int malloc_int(int n, int i, int k) {
    struct b *p = malloc(n * sizeof(struct b));
    if (p == 0) return 0;
    int *q = p[i].z + 2;
    int *r = &p[i].w + 1;
    p[i].z[2] = 5;
    p[i].z[k] = 6;
    free(p);
    return 0;
}

int calloc_int(int n, int i, int k) {
    struct b *p = calloc(n, sizeof(struct b));
    if (p == 0) return 0;
    int *q = p[i].z + k;
    p[i].z[k] = 6;
    free(p);
    return 0;
}

int realloc_int(int n, int i) {
    struct b *p = malloc(sizeof(struct b));
    if (p == 0) return 0;
    struct b *r = realloc(p, n * sizeof(struct b));
    if (r == 0) { free(p); return 0; }
    r[i].z[2] = 5;
    free(r);
    return 0;
}

int nested(int n, int i, int j, int k) {
    struct g *p = malloc(n * sizeof(struct g));
    if (p == 0) return 0;
    p[i].t[j][k] = 5;
    p[i].m[1].z[2] = 6;
    free(p);
    return 0;
}

int malloc_unsigned(unsigned n, int i) {
    struct b *p = malloc(n * sizeof(struct b));
    if (p == 0) return 0;
    int *q = p[i].z + 2;
    free(p);
    return 0;
}

int malloc_size(size_t n, size_t i) {
    struct b *p = malloc(n * sizeof(struct b));
    if (p == 0) return 0;
    p[i].z[2] = 5;
    free(p);
    return 0;
}

int calloc_size(size_t n, size_t i) {
    struct b *p = calloc(n, sizeof(struct b));
    if (p == 0) return 0;
    p[i].z[2] = 5;
    free(p);
    return 0;
}

int in_a_loop(int n) {
    struct b *p = malloc(n * sizeof(struct b));
    if (p == 0) {
        return 0;
    }
    for (int i = 0; i < n; i++) {
        p[i].z[2] = 5;
    }
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 malloc_int(int32 n, int32 i, int32 k) {
    requires 1 <= n and n <= 1000;
    requires 0 <= i and i < n;
    requires 0 <= k and k < 6;
    ensures result == 0;
}

int32 calloc_int(int32 n, int32 i, int32 k) {
    requires 1 <= n and n <= 1000;
    requires 0 <= i and i < n;
    requires 0 <= k and k < 6;
    ensures result == 0;
}

int32 realloc_int(int32 n, int32 i) {
    requires 1 <= n and n <= 1000;
    requires 0 <= i and i < n;
    ensures result == 0;
}

int32 nested(int32 n, int32 i, int32 j, int32 k) {
    requires 1 <= n and n <= 1000;
    requires 0 <= i and i < n;
    requires 0 <= j and j < 2;
    requires 0 <= k and k < 3;
    ensures result == 0;
}

int32 malloc_unsigned(uint32 n, int32 i) {
    requires 1u32 <= n and n <= 1000u32;
    requires 0 <= i and i < 1000 and (i as uint32) < n;
    ensures result == 0;
}

int32 malloc_size(uint64 n, uint64 i) {
    requires 1u64 <= n and n <= 1000u64;
    requires 0u64 <= i and i < n;
    ensures result == 0;
}

int32 calloc_size(uint64 n, uint64 i) {
    requires 1u64 <= n and n <= 1000u64;
    requires 0u64 <= i and i < n;
    ensures result == 0;
}

int32 in_a_loop(int32 n) {
    requires 1 <= n and n <= 1000;
    ensures result == 0;
} by {
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
