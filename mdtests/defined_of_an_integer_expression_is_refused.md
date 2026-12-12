# `defined` of an Integer expression is refused

`defined(e)` claims that the root operation of `e` reaches a value. An
Integer operation always does, so `defined(to_integer(x) + 1)` states
nothing; it is refused rather than read as the C addition it is not.

```c filename=defined_of_an_integer_expression_is_refused.c
int id(int x) { return x; }
```

```click
verifying "defined_of_an_integer_expression_is_refused.c";

int32 id(int32 x) {
    requires defined(to_integer(x) + 1);
    ensures result == x;
}
```

```expect
fail: `defined` of the Integer expression `(to_integer(x) + 1)` states nothing: an Integer operation is always defined; `defined` applies to a C operation
```
