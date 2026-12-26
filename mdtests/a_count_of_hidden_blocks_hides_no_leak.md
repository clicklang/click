# A count of hidden blocks hides no leak

`g` ends with three blocks and returns two. The third is a leak.

```c filename=a_count_of_hidden_blocks_hides_no_leak.c
void get(void);
void eat(void);
void g(void) {
    get();
}
```

```click
verifying "a_count_of_hidden_blocks_hides_no_leak.c";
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
fail: live allocation obligation was neither returned nor freed
```
