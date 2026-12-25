# t

```c filename=t.c
int z;
struct slot { int *p; int v; };
void hide(int *d);
struct slot give(int *d, int n);
int *trade(int *d);
struct slot chg(int *d, struct slot o);
void mut(int *d);
void look(int *d);
void hidem(int *d, int *g);
void mid(int *d);
struct slot givem(int *d, int *g);
int f(void) {
    int y;
    struct slot w;
    y = 10;
    hidem(&z, &y);
    mid(&z);
    w = givem(&z, &y);
    return y;
}
```

```click
verifying "t.c" as file;
abstract resource stash(d: int32*);
resource box(q: int32*) { owns *q; }
extern void hide(int32* d) { consumes *d; produces stash(d); }
extern struct slot give(int32* d, int32 n) { consumes stash(d); produces *d; ensures result.v == n; }
extern int32* trade(int32* d) { consumes stash(d); produces *d; allocates(result, 4); produces *result; ensures result != 0; }
extern void hidem(int32* d, int32* g) { moves_in box(g); produces stash(d); }
extern void mid(int32* d) { owns stash(d); }
extern struct slot givem(int32* d, int32* g) { consumes stash(d); moves_out box(g); }
int32 f() { owns file::z;  ensures result == 10; } by { step_until(call(hidem, 0).entry); fold(box(&y)); step(); step_until(call(givem, 0).entry); step(); unfold(box(&y)); step_until(function.exit); close(); }
```

```expect
pass
```
