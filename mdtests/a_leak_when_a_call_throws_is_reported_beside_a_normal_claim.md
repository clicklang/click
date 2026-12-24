# A leak when a call throws is reported beside a normal claim

`result == 0` says nothing about the path on which `may` throws, and that path
loses the block. The refusal names the leak.

```c filename=a_leak_when_a_call_throws_is_reported_beside_a_normal_claim.c
void may(int32* x);

int32 f(int32* x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    may(x);
    free(p);
    return 0;
}
```

```click
verifying "a_leak_when_a_call_throws_is_reported_beside_a_normal_claim.c";

extern void may(int32* x) throws int32 {
    owns x[0];
}

int32 f(int32* x) throws int32 {
    owns x[0];
    ensures result == 0;
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
