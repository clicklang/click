# Opening equal units hides no lost block

`g` takes three blocks and returns two, whatever its proof opens.

```c filename=opening_equal_units_hides_no_lost_block.c
void get(void);
void g(void) {}
```

```click
verifying "opening_equal_units_hides_no_lost_block.c";
resource r(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
resource w(k: int32) { owns r(k); }
extern void get() { produces r(0); }
void g() {
    consumes 3 of r(0);
    produces r(0);
    produces r(0);
} by {
    unfold(r(0));
    fold(r(0));
    unfold(r(0));
    step_until(function.exit);
    close();
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
