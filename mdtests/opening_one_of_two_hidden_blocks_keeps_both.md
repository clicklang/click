# Opening one of two hidden blocks keeps both

Both blocks are still held after one is opened and closed, and both are freed.

```c filename=opening_one_of_two_hidden_blocks_keeps_both.c
void get(void);
void eat(void);
void g(void) { get(); get(); eat(); eat(); }
```

```click
verifying "opening_one_of_two_hidden_blocks_keeps_both.c";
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
pass
```
