# one returned list does not account for two

Neither list can be opened, as `n` is not known. Each needs a returned list of
its own.

```c filename=one_returned_list_does_not_account_for_two_rejected.c
void get(int n);

void f(int n) {
    get(n);
}
```

```click
verifying "one_returned_list_does_not_account_for_two_rejected.c";

resource list(n: int32) {
    if n > 0 {
        let q: int32* where 0 == 0;
        owns allocation(q, 4);
        owns *q;
        owns list(n - 1);
    }
}

extern void get(int32 n) {
    produces list(n);
}

void f(int32 n) {
    owns list(n);
}
```

```expect
fail: resource may still own a live allocation, and is neither returned nor unfolded
```
