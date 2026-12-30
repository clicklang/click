# `sizeof` an array of structs counts its elements

As an object, as the type `__typeof__` names, in a constant, and for the row
of a two-dimensional array.

```c filename=sizeof_an_array_of_structs_counts_its_elements.c
struct pair {
    char tag;
    int value;
};
struct pair table[4];
int object(void) {
    struct pair rows[2][3];
    return sizeof(table) + sizeof(rows);
}
int type(void) {
    return sizeof(__typeof__(table));
}
int constant(void) {
    char bytes[sizeof(table)];
    return sizeof(bytes);
}
int row(void) {
    struct pair rows[2][3];
    return sizeof(__typeof__(*rows));
}
```

```click
verifying "sizeof_an_array_of_structs_counts_its_elements.c";

int32 object() {
    ensures result == 80;
} by {
    step_until(function.exit);
    close();
}

int32 type() {
    ensures result == 32;
} by {
    step_until(function.exit);
    close();
}

int32 constant() {
    ensures result == 32;
} by {
    step_until(function.exit);
    close();
}

int32 row() {
    ensures result == 24;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
