# Mixed-sort calls use their written read point during unfold

```c filename=mixed_point.c
uint16 replace_word(uint16 *a) {
    uint16 old = a[0];
    a[0] = 7;
    return old;
}
```

```click
verifying "mixed_point.c";

function nested_word(x: uint16) -> uint16 { x }
function mixed_word(x: uint16, n: Integer) -> uint16 {
    if n == 0 { x } else { x }
}

uint16 replace_word(uint16 *a) {
    owns a[0..1];
    requires a[0] > 1000;
    ensures result == at(function.entry, mixed_word(nested_word(a[0]), to_integer(a[0])));
} by {
    have at(function.entry, mixed_word(nested_word(a[0]), to_integer(a[0]))) == at(function.entry, a[0]) by {
        reveal(at(function.entry, mixed_word(nested_word(a[0]), to_integer(a[0]))));
        reveal(at(function.entry, nested_word(a[0])));
        close();
    }
}
```

```expect
pass
```
