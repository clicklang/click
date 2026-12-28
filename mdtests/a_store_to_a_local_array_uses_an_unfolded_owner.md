# A store to a local array uses the owner an unfold returned

The program that `a_store_to_a_local_array_needs_its_folded_owner.md` refuses,
with the resource unfolded for the store. The second value is what it returns.

```c filename=a_store_to_a_local_array_uses_an_unfolded_owner.c
int check(int *p) { return *p; }
int use(void) { int a[1]; a[0] = 0; a[0] = 7; return check(a); }
```

```click
verifying "a_store_to_a_local_array_uses_an_unfolded_owner.c";

resource cell(p: int32*) { owns *p; fact *p == 0; }
resource seven(p: int32*) { owns *p; fact *p == 7; }

int32 check(int32* p) { owns seven(p); ensures result == 7; } by {
    observe(seven(p)); step_until(function.exit); close();
}

int32 use() { ensures result == 7; } by {
    step(); step(); fold(cell(a)); unfold(cell(a)); step(); fold(seven(a));
    step(); unfold(seven(a)); step_until(function.exit); close();
}
```

```expect
pass
```
