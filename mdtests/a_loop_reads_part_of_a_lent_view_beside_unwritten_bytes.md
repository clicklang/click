# A loop reads part of a lent view beside unwritten bytes

The loop holds the middle of `views z[0..8]`. The caller lent it, so it holds
none of the unwritten bytes at `p`, and `q` may name it.

```c filename=a_loop_reads_part_of_a_lent_view_beside_unwritten_bytes.c
int f(unsigned char *p, unsigned char *z, unsigned char *q) {
    int i = 0;
    int s = 0;
    while (i < 2) {
        s = q[3];
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "a_loop_reads_part_of_a_lent_view_beside_unwritten_bytes.c";

int32 f(uint8* p, uint8* z, uint8* q) {
    owns uninitialized(p[0..4]);
    views z[0..8];
    requires q == z;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        views z[2..6];
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
