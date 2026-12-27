# A separation does not outlive a refolded member instance

The member `c` has a field, and the store changes the range it covers, so the `vec`
folded around it afterwards covers `*slot`.

```c filename=a_separation_does_not_outlive_a_refolded_member_instance.c
void f(int *n, int *d, int *slot) { *n = 2; }
```

```click
verifying "a_separation_does_not_outlive_a_refolded_member_instance.c";
resource part(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { owns c: part(n, d); }
void f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires slot == &d[1];
    requires separate(vec(n, d), memory(*slot));
} by {
    let { c: c } = unfold(vec(n, d));
    unfold(c);
    step();
    fold(c);
    fold(vec(n, d), { c: c });
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(
```
