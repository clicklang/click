# A count of hidden blocks returns each block

`g` frees one of two equal blocks, takes another and returns two.

```c filename=a_count_of_hidden_blocks_returns_each_block.c
void get(void);
void eat(void);
void g(void) {
    eat();
    get();
}
```

```click
verifying "a_count_of_hidden_blocks_returns_each_block.c";
resource r(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
extern void get() { produces r(0); }
extern void eat() { consumes r(0); }
void g() { owns 2 of r(0); }
```

```expect
pass
```
