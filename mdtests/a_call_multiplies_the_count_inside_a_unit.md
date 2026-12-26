# A call multiplies the count inside a unit

Two of `w3(0)` hold six of `t(0)`, not five.

```c filename=a_call_multiplies_the_count_inside_a_unit.c
void eat2(void);
void g(void) { eat2(); }
```

```click
verifying "a_call_multiplies_the_count_inside_a_unit.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
resource w3(k: int32) { owns 3 of t(k); }
extern void eat2() { consumes 2 of w3(0); }
void g() { consumes 5 of t(0); }
```

```expect
fail: missing resource fact `owns w3(0) (quantity 2)`
```
