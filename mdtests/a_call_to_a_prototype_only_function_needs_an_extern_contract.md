# A call to a prototype-only C function needs an `extern` contract

`f` calls `change`, which the verified C source only declares. With no body
and no contract, nothing says what the call does, so verifying `f` is refused
with a request for an `extern` contract
([`a_contract_for_a_prototype_only_function_is_written_extern.md`](a_contract_for_a_prototype_only_function_is_written_extern.md)
shows one). Before this refusal, the call stopped as an unclassified internal
error.

```c filename=a_call_to_a_prototype_only_function_needs_an_extern_contract.c
void change(int *slot, int v);
void f(int *p) { change(p, 3); }
```

```click
verifying "a_call_to_a_prototype_only_function_needs_an_extern_contract.c";

void f(int32* p) {
    owns *p;
    ensures *p == 3;
}
```

```expect
fail: unknown function `change`: no verified source defines it and the sidecar declares no contract for it
```
