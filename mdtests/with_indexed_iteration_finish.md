# An indexed resource scope keeps the enclosing iteration goal

The body opens slot 1 and decrements `n`. One arm returns from the function.
The other finishes the iteration by proving the back edge. Both must restore
the original slot even though `n` is now zero.

```c filename=count_down.c
int count_down(int *p, int *f, int n, int flag) {
    while (n > 0) {
        n--;
        if (flag == 0) {
            return n;
        } else {
            n = 0;
        }
    }
    return n;
}
```

```click
verifying "count_down.c";

resource slots(data: int32*, free_slots: int32*, capacity: int32) {
    field tag: int32;
    owns free_slots[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if free_slots[k] == 1 {
            owns data[k..k + 1];
        }
    }
}

int32 count_down(int32* p, int32* f, int32 n, int32 flag) {
    owns r: slots(p, f, 2);
    requires f[1] == 1;
    requires n >= 0;
    requires n <= 1;
    ensures result >= 0;
} by {
    loop {
        invariant n >= 0 and n <= 1;
        decreases n;
        maintain by {
            with(r) {
                have n == 1;
                have f[n] == 1;
                with(r[n]) {
                    step();
                    branch {
                        true => { step(); }
                        false => { finish(); step(); }
                    }
                }
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```
