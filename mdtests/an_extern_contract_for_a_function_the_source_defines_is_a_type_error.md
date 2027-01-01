# An extern contract for a function the source defines is a type error

`extern` states a contract that Click assumes. The source here has the body, so
the contract has to be proved.

```c filename=an_extern_contract_for_a_function_the_source_defines_is_a_type_error.c
int f(int x) { return 1; }
```

```click
verifying "an_extern_contract_for_a_function_the_source_defines_is_a_type_error.c";

extern int32 f(int32 x) {
    ensures result == 1;
}
```

```expect
fail: external function `f` is also defined by a `verifying` source
```
