# `program::x` under a match arm that binds `x` is not the bound variable

`program::x` is the parameter, which is 1. In a proof, a match arm that binds `x` to 5
used to capture it, and this false `have` closed.

```c filename=program_name_under_a_match_arm_does_not_read_the_bound_variable.c
int32 f(int32 x) { return 0; }
```

```click
verifying "program_name_under_a_match_arm_does_not_read_the_bound_variable.c";

spec enum Item { Empty, Full(int32) }

int32 f(int32 x) {
    requires x == 1;
    ensures result == 0;
} by {
    have (match Item::Full(5) { Item::Empty => 5, Item::Full(x) => program::x }) == 5 by { close(); }
    step();
    close();
}
```

```expect
fail: could not establish
```
