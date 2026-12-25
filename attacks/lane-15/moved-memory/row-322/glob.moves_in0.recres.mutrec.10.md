# t

```c filename=t.c
int z;
int s;
struct slot { int *p; };
void hide(int *d, int *g);
void mut(int *d);
void other(void);
struct slot mutrec(int *d);
struct slot give(int *d, int *g);
int f(int c) {
    struct slot w;
    struct slot v;
    int r;
    s = 10;
    hide(&z, &s);
    v = mutrec(&z);
    w = give(&z, &s);
    r = s;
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
extern struct slot give(int32* d, int32* g) { consumes stash(d); produces box(d); moves_out box(result.p); ensures result.p == g; }
int32 f(int32 c) { consumes file::z; owns file::s; ensures result == 10; } by { step_until(call(hide, 0).entry); fold(box(&file::s)); step(); step_until(call(give, 0).entry); step(); unfold(box(&file::s)); step_until(function.exit); close(); }
```

```expect
pass
```
