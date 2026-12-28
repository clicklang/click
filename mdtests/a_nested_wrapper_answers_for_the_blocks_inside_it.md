# A nested wrapper answers for the blocks inside it

`ww(0)` holds two blocks. The third is a leak.

```c filename=a_nested_wrapper_answers_for_the_blocks_inside_it.c
void get(void);
void g(void) { get(); get(); get(); }
```

```click
verifying "a_nested_wrapper_answers_for_the_blocks_inside_it.c";
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
resource w(k: int32) { owns b(k); }
resource ww(k: int32) {
    owns w(k);
    owns b(k);
}
extern void get() { produces b(0); }
void g() {
    produces ww(0);
} by {
    step_until(function.exit);
    fold(w(0));
    fold(ww(0));
    close();
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
