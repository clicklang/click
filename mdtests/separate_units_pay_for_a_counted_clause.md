# Separate units pay for a counted clause

Each `get()` returns a block of its own, and `eat2()` takes both.

```c filename=separate_units_pay_for_a_counted_clause.c
void get(void);
void eat2(void);
void g(void) {
    get(); get(); eat2();
}
```

```click
verifying "separate_units_pay_for_a_counted_clause.c";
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
pass
```
