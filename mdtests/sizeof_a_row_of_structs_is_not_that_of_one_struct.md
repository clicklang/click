# `sizeof` a row of structs is not that of one struct

`*rows` is an array of three structs, 24 bytes. Click does not model the
operand, and does not take it for a struct.

```c filename=sizeof_a_row_of_structs_is_not_that_of_one_struct.c
struct pair {
    char tag;
    int value;
};
int size(void) {
    struct pair rows[2][3];
    return sizeof(*rows);
}
```

```click
verifying "sizeof_a_row_of_structs_is_not_that_of_one_struct.c";

int32 size() {
    ensures result == 8;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail:`sizeof` of an expression requires a modeled scalar or pointer operand
```
