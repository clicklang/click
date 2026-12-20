# Whole-object ownership uses a record's actual size

The two byte fields occupy two bytes together. Owning the whole object
permits an update of its first field without requiring any adjacent storage.

```c filename=two_byte_struct_uses_its_declared_stride.c
struct pair_of_bytes { char a; char b; };

void set(struct pair_of_bytes *q) {
    q->a = 1;
}
```

```click
verifying "two_byte_struct_uses_its_declared_stride.c";

void set(struct pair_of_bytes* q) {
    owns *q;
    ensures q->a == 1;
}
```

```expect
pass
```
