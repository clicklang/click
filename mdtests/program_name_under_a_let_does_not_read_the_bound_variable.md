# `program::x` under a `let` that binds `x` is not the bound variable

`program::x` is the parameter, which is 1. In a proof, a `let` that binds `x` to 5
used to capture it, and this false `have` closed.

```c filename=program_name_under_a_let_does_not_read_the_bound_variable.c
int32 f(int32 x) { return 0; }
```

```click
verifying "program_name_under_a_let_does_not_read_the_bound_variable.c";

spec enum Item { Empty, Full(int32) }

int32 f(int32 x) {
    requires x == 1;
    ensures result == 0;
} by {
    have (let x: int32 = 5; program::x) == 5 by { close(); }
    step();
    close();
}
```

```expect
fail: could not establish
```
