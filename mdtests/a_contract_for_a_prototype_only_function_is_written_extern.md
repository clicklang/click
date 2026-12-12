# A contract for a prototype-only C function is written `extern`

`change` has only a prototype in the verified C source, so there is no body to
verify against its contract. A plain contract for it is refused, and the
refusal names the spelling that fits: an `extern` contract, which Click trusts
at each call instead of verifying
([`external_function_contract_call.md`](external_function_contract_call.md)).
Before this refusal, the plain contract stopped as an unclassified internal
error.

```c filename=a_contract_for_a_prototype_only_function_is_written_extern.c
void change(int *slot, int v);
void f(int *p) { change(p, 3); }
```

```click
verifying "a_contract_for_a_prototype_only_function_is_written_extern.c";

void change(int32* slot, int32 v) {
    owns *slot;
    ensures *slot == v;
}

void f(int32* p) {
    owns *p;
    ensures *p == 3;
}
```

```expect
fail: `change` is not defined by any `verifying` source, so its contract has no body to verify
```
