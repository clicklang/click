# Opening one of two hidden blocks hides no leak

Two blocks are held and one is freed. Opening and closing a resource first does
not lose track of the other.

```c filename=opening_one_of_two_hidden_blocks_hides_no_leak.c
void get(void);
void eat(void);
void g(void) { get(); get(); eat(); }
```

```click
verifying "opening_one_of_two_hidden_blocks_hides_no_leak.c";
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
extern void get() { produces b(0); }
extern void eat() { consumes b(0); }
void g() {
    ensures 0 == 0;
} by {
    step();
    step();
    unfold(b(0));
    fold(b(0));
    step_until(function.exit);
    close();
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
