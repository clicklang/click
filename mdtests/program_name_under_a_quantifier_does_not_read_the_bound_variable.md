# `program::x` under a quantifier over `x` is not the bound variable

`program::x` is the parameter, which is 1, so it does not equal every `x`. The
quantifier used to capture it, and this false claim verified.

```c filename=program_name_under_a_quantifier_does_not_read_the_bound_variable.c
int32 f(int32 x) { return 0; }
```

```click
verifying "program_name_under_a_quantifier_does_not_read_the_bound_variable.c";

int32 f(int32 x) {
    requires x == 1;
    ensures forall (x: int32) { program::x == x };
}
```

```expect
fail: program::x == x
```
