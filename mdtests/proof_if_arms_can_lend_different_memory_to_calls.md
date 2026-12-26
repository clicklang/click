# Proof `if` arms can lend different memory to calls

Each arm makes one call, and the two calls can write different memory.

```c filename=t.c
struct s { int *d; };
void ea(int *x);
void eb(int *y);
int j(struct s *x, struct s *y, int n) {
    if (n > 0) {
        ea(x->d);
    } else {
        eb(y->d);
    }
    return 0;
}
```

```click
verifying "t.c";

extern void ea(int32* x) { owns x[0..1]; ensures 0 == 0; }
extern void eb(int32* y) { owns y[0..1]; ensures 0 == 0; }

int32 j(struct s* x, struct s* y, int32 n) {
    owns *x;
    owns *y;
    owns x->d[0..1];
    owns y->d[0..1];
    ensures result == 0;
} by {
    if n > 0 { step(); step(); } else { step(); step(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
