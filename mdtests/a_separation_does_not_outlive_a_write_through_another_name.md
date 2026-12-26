# A separation does not outlive a write through another name

`part(n, d)` only views `*n`. The body finds that `m` is `n`, so the store may
change what the folded resource covers.

```c filename=a_separation_does_not_outlive_a_write_through_another_name.c
int f(int *n, int *m, int *d, int *slot) { *m = 2; return 1; }
```

```click
verifying "a_separation_does_not_outlive_a_write_through_another_name.c";

resource part(n: int32*, d: int32*) { views *n; owns d[0..*n]; }

int32 f(int32* n, int32* m, int32* d, int32* slot) {
    consumes part(n, d);
    owns *m;
    requires *n == 1;
    requires separate(part(n, d), memory(*slot));
} by {
    step();
    have separate(part(n, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(part(n, d), memory(slot[0..1]))`
```
