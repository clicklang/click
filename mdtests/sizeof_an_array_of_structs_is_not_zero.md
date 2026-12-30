# `sizeof` an array of structs is not zero

The array has four elements of 8 bytes.

```c filename=sizeof_an_array_of_structs_is_not_zero.c
struct pair {
    char tag;
    int value;
};
struct pair table[4];
int size(void) {
    return sizeof(table);
}
```

```click
verifying "sizeof_an_array_of_structs_is_not_zero.c";

int32 size() {
    ensures result == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail:left side evaluated to 32, right side evaluated to 0
```
