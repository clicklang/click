# A contract casts a displaced byte view to a struct pointer

The second record of `a` is `a + 1`, or the bytes 8 past `a` read as a
`struct pair`. A struct pointer cast accepts an offset from a byte view, not
only the view itself, so a proof can write the pointer a call's argument
expands to.

```c filename=pair.c
struct pair {
    int key;
    int value;
};

int second_value(struct pair *a) {
    return (a + 1)->value;
}
```

```click
verifying "pair.c";

int32 second_value(struct pair* a) {
    views a[0..2];
    ensures result == a[1].value;
    ensures result == (((a as (uint8 *)) + 8) as (struct pair *))->value;
}
```

```expect
pass
```
