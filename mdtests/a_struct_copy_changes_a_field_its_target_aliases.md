# A struct copy changes a field its target aliases

`to` is the address of `both->first`, so the copy replaces that field. Owning the
whole of `both` does not keep it.

```c filename=a_struct_copy_changes_a_field_its_target_aliases.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };
struct pair { struct packet first; struct packet second; };

int32 aliased(struct pair *both, struct packet *to) {
    *to = both->second;
    return both->first.payload.number;
}
```

```click
verifying "a_struct_copy_changes_a_field_its_target_aliases.c";

int32 aliased(struct pair *both, struct packet *to) {
    requires to == &both->first;
    owns *both;
    ensures result == old(both->first.payload.number);
}
```

```expect
fail: `ensures result == old(both->first.payload.number)` failed
```
