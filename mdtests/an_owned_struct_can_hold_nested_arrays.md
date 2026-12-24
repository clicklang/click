# An owned struct can hold arrays of arrays

`owns *s` covers every element of a nested array field. Each element is its
own cell, so a store to one leaves the others as they were.

```c filename=nested.c
struct grid { int a[2][2]; int t; };
struct cube { int a[2][3][2]; int t; };

int untouched(struct grid *s) {
    return 0;
}

int through_pointer(struct grid *s) {
    int *p = &s->a[1][1];
    return *p;
}

int chosen(struct grid *s, int i, int j) {
    int *p = &s->a[i][j];
    return *p;
}

int stores(struct cube *s) {
    s->a[0][2][1] = 1;
    s->a[1][0][1] = 4;
    return s->a[0][2][1];
}
```

```click
verifying "nested.c";

int32 untouched(struct grid* s) {
    owns *s;
    ensures result == 0;
}

int32 through_pointer(struct grid* s) {
    owns *s;
    ensures result == old(s->a[1][1]);
}

int32 chosen(struct grid* s, int32 i, int32 j) {
    owns *s;
    requires 0 <= i;
    requires i < 2;
    requires 0 <= j;
    requires j < 2;
    ensures result == old(s->a[i][j]);
}

int32 stores(struct cube* s) {
    owns *s;
    ensures result == 1;
}
```

```expect
pass
```
