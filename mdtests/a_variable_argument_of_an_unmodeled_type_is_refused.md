# A variable argument of an unmodeled type is refused

The variadic frontend accepts pointers to plain `char` and to `int`.
Passing a `long *` is refused at the call, even when the contract
ignores all the variable arguments.

```c filename=a_variable_argument_of_an_unmodeled_type_is_refused.c
int report(int code, ...);

int run(long *p) {
    return report(1, p);
}
```

```click
verifying "a_variable_argument_of_an_unmodeled_type_is_refused.c";

extern int32 report(int32 code, ...args) {
    ensures result == code;
}

int32 run(long* p) {
    ensures result == 1;
}
```

```expect
fail:a_variable_argument_of_an_unmodeled_type_is_refused.c:4: argument 2 of `report` has type `long *`
```
