# A count known positive after a test is observed to read

`k > 0` is learned after entry, so `observe` gives the read there.

```c filename=a_count_known_positive_after_a_test_is_observed_to_read.c
int f(int *p, int k) { if (k > 0) { return p[0]; } return 0; }
```

```click
verifying "a_count_known_positive_after_a_test_is_observed_to_read.c";

resource written(q: int32*) { owns q[0..1]; }

int32 f(int32* p, int32 k) {
    requires 0 <= k;
    consumes k of written(p);
} by {
    if k > 0 {
        observe(k of written(p));
        step();
        step();
    } else {
        step();
        step();
    }
}
```

```expect
pass
```
