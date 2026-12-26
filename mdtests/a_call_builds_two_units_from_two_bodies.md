# A call builds two units from two bodies

Two of `w3(0)` hold two times three of `t(0)`.

```c filename=a_call_builds_two_units_from_two_bodies.c
void eat2(void);
void g(void) { eat2(); }
```

```click
verifying "a_call_builds_two_units_from_two_bodies.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
resource w3(k: int32) { owns 3 of t(k); }
extern void eat2() { consumes 2 of w3(0); }
void g() { consumes 6 of t(0); }
```

```expect
pass
```
