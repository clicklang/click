# `realloc` keeps the prefix of char and floating-point blocks

A block of `char`, `signed char`, `float` or `double` grows like one of any
other scalar type: the elements it held keep their values.

```c filename=scalars.c
#include <stdlib.h>
int grow_char(void) {
    char *p = malloc(4 * sizeof(char));
    if (!p) return 1;
    p[0] = 5;
    char *t = realloc(p, 8 * sizeof(char));
    if (!t) { free(p); return 1; }
    int kept = t[0] == 5;
    free(t);
    return kept;
}
int grow_signed_char(void) {
    signed char *p = malloc(4 * sizeof(signed char));
    if (!p) return 1;
    p[0] = 5;
    signed char *t = realloc(p, 8 * sizeof(signed char));
    if (!t) { free(p); return 1; }
    int kept = t[0] == 5;
    free(t);
    return kept;
}
int grow_float(void) {
    float *p = malloc(4 * sizeof(float));
    if (!p) return 1;
    p[0] = 5;
    float *t = realloc(p, 8 * sizeof(float));
    if (!t) { free(p); return 1; }
    int kept = t[0] == 5;
    free(t);
    return kept;
}
int grow_double(void) {
    double *p = malloc(4 * sizeof(double));
    if (!p) return 1;
    p[0] = 5;
    double *t = realloc(p, 8 * sizeof(double));
    if (!t) { free(p); return 1; }
    int kept = t[0] == 5;
    free(t);
    return kept;
}
```

```click
verifying "scalars.c";

int32 grow_char() {
    ensures result == 1;
}

int32 grow_signed_char() {
    ensures result == 1;
}

int32 grow_float() {
    ensures result == 1;
}

int32 grow_double() {
    ensures result == 1;
}
```

```expect
pass
```
