# A normal claim is vacuous when a call throws without a leak

`f` frees its block before `may` can throw, so the throwing path loses nothing
and `result == 0` is owed only on return.

```c filename=a_normal_claim_is_vacuous_when_a_call_throws_without_a_leak.c
void may(int32* x);

int32 f(int32* x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    free(p);
    may(x);
    return 0;
}
```

```click
verifying "a_normal_claim_is_vacuous_when_a_call_throws_without_a_leak.c";

extern void may(int32* x) throws int32 {
    owns x[0];
}

int32 f(int32* x) throws int32 {
    owns x[0];
    ensures result == 0;
}
```

```expect
pass
```
