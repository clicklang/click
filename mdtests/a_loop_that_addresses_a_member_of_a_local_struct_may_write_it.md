# A loop that addresses a member of a local struct may write it

A struct stands for its own storage, unlike a pointer to one, so `&t.data[0]`
exposes `t`.

```c filename=t.c
struct cell { int len; int data[4]; int tail; };
void fill(int *p, int v);
int f(void) { int i; struct cell t; t.data[0] = 1; t.tail = 2; for (i = 0; i < 2; i++) { fill(&t.data[0], 5); } return t.data[0]; }
```

```click
verifying "t.c";
extern void fill(int32* p, int32 v) { owns p[0..1]; ensures p[0] == v; }
int32 f() {
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
