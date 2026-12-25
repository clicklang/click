# A call shows `requires defined` of a converted sum

The conversion does not hide the sum: `f` knows nothing about `p`, so it
cannot show that `p + k` stays in `p`'s object.

```c filename=run.c
int g(char *p, long k) { return 0; }
int f(char *p, long k) { return g(p, k); }
```

```click
verifying "run.c";

int32 g(char* p, int64 k) {
    requires defined((p + k) as (int32 *));
    ensures result == 0;
}

int32 f(char* p, int64 k) { ensures result == 0; }
```

```expect
fail: precondition clause 1 of `g`
```
