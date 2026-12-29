# a view of an element an owned array holds is refused

With `i == 7` the view is of `a[6]`, which the function also owns.

```c filename=a_view_of_an_element_an_owned_array_holds_is_refused.c
int one_name(int *a, int i) {
    return a[4];
}
```

```click
verifying "a_view_of_an_element_an_owned_array_holds_is_refused.c";

int32 one_name(int32* a, int32 i) {
    requires i == 7;
    owns a[4..7];
    views a[6..i];
}
```

```expect
fail: the contract's `views` clause overlaps its own `owns` clause
```
