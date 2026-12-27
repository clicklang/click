# A written close lets a wrapper answer for one block

`close()` finds `w(0)` in either block. The other one is a leak.

```c filename=a_written_close_lets_a_wrapper_answer_for_one_block.c
void get(void);
void g(void) { get(); get(); }
```

```click
verifying "a_written_close_lets_a_wrapper_answer_for_one_block.c";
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
    produces w(0);
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
