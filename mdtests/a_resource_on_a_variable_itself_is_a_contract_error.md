# A resource on a variable itself is a contract error

`viewable(x)` names the variable `x` itself, which a contract cannot own. The
refusal says to write `*x` and is reported as the contract's error, not as
an internal error of Click
(`verification_preserves_diagnoses_through_loop_and_contract_wrappers`
checks its heading).

```c filename=viewable_variable.c
uint32 f(uint32 x) {
    return x;
}
```

```click
verifying "viewable_variable.c";

uint32 f(uint32 x) {
    requires viewable(x);
    ensures result == x;
}
```

```expect
fail: `x` alone names the variable itself, which a contract cannot own; write `*x` for the object it points at
```
