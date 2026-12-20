# An array parameter of record type is adjusted to a pointer

The array declarator gives `entries` the same type as `struct header *entries`.
The arrow in the contract selects the first record's field at its declared
offset, after the tag and padding.

```c filename=header.c
struct header { char magic; int length; };

int get(struct header entries[]) {
    return entries->length;
}

int first(struct header entries[]) {
    return entries[0].length;
}
```

```click
verifying "header.c";

int32 get(struct header entries[]) {
    views entries->length;
    ensures result == entries->length;
}

int32 first(struct header entries[]) {
    views entries[0].length;
    ensures result == entries->length;
}
```

```expect
pass
```
