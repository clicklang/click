# t

```c filename=t.c
int z;
struct slot { int *p; };
void hide(int *d, int *g);
void mut(int *d);
void other(void);
struct slot mutrec(int *d);
int * give(int *d, int *g);
int f(int c, int *a) {
    int *w;
    struct slot v;
    int r;
    a[2] = 10;
    hide(&z, &a[2]);
    v = mutrec(&z);
    w = give(&z, &a[2]);
    free(w);
    r = a[2];
    return r;
}
```

```click
verifying "t.c" as file;
abstract resource stash(d: int32*);
resource box(q: int32*) { owns *q; }
extern void hide(int32* d, int32* g) { consumes *d; moves_in box(g); produces stash(d); }
extern void mut(int32* d) { owns stash(d); }
extern void other() { ensures 0 == 0; }
extern struct slot mutrec(int32* d) { owns stash(d); ensures 0 == 0; }
extern int32* give(int32* d, int32* g) { consumes stash(d); produces box(d); moves_out box(g); allocates(result, 4); produces *result; ensures result != 0; }
int32 f(int32 c, int32* a) { consumes file::z; owns a[0..4]; ensures result == 10; } by { step_until(call(hide, 0).entry); fold(box(&a[2])); step(); step_until(call(give, 0).entry); step(); unfold(box(&a[2])); step_until(function.exit); close(); }
```

```expect
pass
```
