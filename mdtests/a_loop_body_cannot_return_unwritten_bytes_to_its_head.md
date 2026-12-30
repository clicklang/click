# A loop body cannot return unwritten bytes to its head

The loop holds `d[0..1]`, a claim that the bytes are written, and `use` may leave
them unwritten. The second visit would read them.

```c filename=a_loop_body_cannot_return_unwritten_bytes_to_its_head.c
void use(int *d);
int f(int *d) {
    int i;
    int s;
    i = 0;
    s = 0;
    while (i < 3) {
        s = d[0];
        use(d);
        i = i + 1;
    }
    return s;
}
```

```click
verifying "a_loop_body_cannot_return_unwritten_bytes_to_its_head.c";

resource cell(d: int32*) {
    owns uninitialized(d[0..1]);
}

extern void use(int32* d) {
    owns cell(d);
}

int32 f(int32* d) {
    owns d[0..1];
} by {
    step();
    step();
    step();
    step();
    loop l {
        decreases 3 - to_integer(i);
        invariant 0 <= i and i <= 3;
        owns d[0..1];
        initialize by close();
        maintain by {
            step();
            fold(cell(d));
            step();
            unfold(cell(d));
            step();
            close();
        }
    }
    step();
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
