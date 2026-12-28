# A returned block answers for one held block

`g` takes two blocks and returns one, inside `w(0)`. The other is a leak.

```c filename=a_returned_block_answers_for_one_held_block.c
void get(void);
void g(void) { get(); get(); }
```

```click
verifying "a_returned_block_answers_for_one_held_block.c";
resource r(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
resource w(k: int32) { owns r(k); }
extern void get() { produces r(0); }
void g() {
    produces w(0);
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
