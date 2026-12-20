# Adding to an array of records retains the nominal pointee

The array decays to a pointer to its first record. Adding one must skip
the whole record, including the padding before `value`, and leave a pointer
on which `->value` still means the field of `struct item`.

```c filename=items.c
struct item { unsigned char tag; int value; };
int second(void) {
    struct item items[2];
    items[0].value = 19;
    items[1].value = 37;
    return (items + 1)->value;
}
```

```click
verifying "items.c";
int32 second() {
    ensures result == 37;
}
```

```expect
pass
```
