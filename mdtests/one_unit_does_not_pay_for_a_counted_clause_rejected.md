# One unit does not pay for a counted clause

`eat2()` takes two blocks, and only one is held.

```c filename=one_unit_does_not_pay_for_a_counted_clause_rejected.c
void get(void);
void eat2(void);
void g(void) {
    get(); eat2();
}
```

```click
verifying "one_unit_does_not_pay_for_a_counted_clause_rejected.c";
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
extern void get() { produces b(0); }
extern void eat2() { consumes 2 of b(0); }
void g() { ensures 0 == 0; }
```

```expect
fail: missing resource fact
```
