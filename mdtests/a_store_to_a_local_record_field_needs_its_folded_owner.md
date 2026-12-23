# A store to a local record field needs the owner a fold took

As for a local array: `cell(&s.x)` owns the field, so `s.x = 7` cannot write it.

```c filename=a_store_to_a_local_record_field_needs_its_folded_owner.c
struct S { int x; };
int check(int *p) { return *p; }
int use(void) { struct S s; s.x = 0; s.x = 7; return check(&s.x); }
```

```click
verifying "a_store_to_a_local_record_field_needs_its_folded_owner.c";

resource cell(p: int32*) { owns *p; fact *p == 0; }

int32 check(int32* p) { owns cell(p); ensures result == 0; } by {
    observe(cell(p)); step_until(function.exit); close();
}

int32 use() { ensures result == 0; } by {
    step(); step(); fold(cell(&s.x)); step(); step_until(function.exit); close();
}
```

```expect
fail: missing resource fact `owns s`
```
