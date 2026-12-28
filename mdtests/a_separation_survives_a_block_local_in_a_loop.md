# A separation survives a block local in a loop

A local declared in the body of a loop dies at the end of each iteration. Its
storage is none of the buffer's.

```c filename=a_separation_survives_a_block_local_in_a_loop.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int k = 0; while (k < 3) { int i = 0; while (i < 2) { { int t = i; *q = t; } i = i + 1; } *q = k; k = k + 1; }
}
```

```click
import click::separation;
verifying "a_separation_survives_a_block_local_in_a_loop.c";
resource R(p: struct vec*) {
    owns *p;
    owns p->data[0..4];
}
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
    owns R(n);
    owns R(m);
    owns *q;
    requires separate(R(n), memory(*z));
    ensures separate(R(n), memory(*z));
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= k;
        invariant k <= 3;
        invariant separate(R(n), memory(*z));
        decreases 3 - k;
        owns R(n);
        owns R(m);
        owns *q;
        maintain by {
            step();
            step();
            loop {
                invariant 0 <= i;
                invariant i <= 2;
                invariant 0 <= k;
                invariant k < 3;
                invariant separate(R(n), memory(*z));
                decreases 2 - i;
                owns R(n);
                owns R(m);
                owns *q;
                maintain by {
                    unfold(R(n));
                    step();
                    step();
                    step();
                    fold(R(n));
                    step();
                    close();
                }
            }
            step();
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
