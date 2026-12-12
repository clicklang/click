# A resource with witnesses can be named and refolded without model fields

After opening the named instance, its captured witness can be read through
the instance name or the resource application. The fold uses the captured
value to spell its body obligation after the write.

```c filename=named_witness_only_resource_refolds.c
struct holder {
    int32 count;
    int32* target;
};

void bump(struct holder* h) {
    h->count = h->count + 1;
}
```

```click
resource holder_of(h: struct holder*) {
    owns *h;
    let cell: int32* where h->target == cell and (h->count < 200 or cell == 0);
}

verifying "named_witness_only_resource_refolds.c";

void bump(struct holder* h) {
    requires h != 0;
    requires h->count < 100;
    owns r: holder_of(h);
} by {
    unfold(r);
    have r.cell == holder_of(h).cell by close();
    have h->target == r.cell by close();
    step_until(function.exit);
    fold(r);
    close();
}
```

```expect
pass
```
