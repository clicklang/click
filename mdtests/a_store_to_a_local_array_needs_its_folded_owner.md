# A store to a local array needs the owner a fold took

Folding `cell(a)` moves ownership of `a[0]` into the resource, together with the
fact that it is zero. A store by name has no second right to write it, so the
folded fact cannot be made false.

```c filename=a_store_to_a_local_array_needs_its_folded_owner.c
int check(int *p) { return *p; }
int use(void) { int a[1]; a[0] = 0; a[0] = 7; return check(a); }
```

```click
verifying "a_store_to_a_local_array_needs_its_folded_owner.c";

resource cell(p: int32*) { owns *p; fact *p == 0; }

int32 check(int32* p) { owns cell(p); ensures result == 0; } by {
    observe(cell(p)); step_until(function.exit); close();
}

int32 use() { ensures result == 0; } by {
    step(); step(); fold(cell(a)); step(); step_until(function.exit); close();
}
```

```expect
fail: missing resource fact `owns a[0..1]`
```
