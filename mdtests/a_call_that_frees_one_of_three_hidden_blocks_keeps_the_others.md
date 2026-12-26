# A call that frees one of three hidden blocks keeps the others

The two units left stay folded, and still hide live blocks. The call that
follows returns one more.

```c filename=a_call_that_frees_one_of_three_hidden_blocks_keeps_the_others.c
void get(void);
void eat(void);
void g(void) {
    eat();
    get();
}
```

```click
verifying "a_call_that_frees_one_of_three_hidden_blocks_keeps_the_others.c";
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
extern void get() { produces b(0); }
extern void eat() { consumes b(0); }
void g() { owns 3 of b(0); }
```

```expect
pass
```
