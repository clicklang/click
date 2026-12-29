# a view of no element beside an owned array is kept

The facts leave the viewed range no element. It ends where it starts, just
behind the owned one, under the same name or another, and overlaps nothing.

```c filename=a_view_of_no_element_beside_an_owned_array_is_kept.c
void peek(const int *c, int count);

int one_name(int *a, int i) {
    peek(a + 7, 0);
    return a[4];
}

int two_names(int *a, int *q, int i) {
    return a[4];
}

int at_most_none(int *a, int *e, int i) {
    return e[1];
}
```

```click
verifying "a_view_of_no_element_beside_an_owned_array_is_kept.c";

extern void peek(const int32* c, int32 count) {
    requires 0 <= count;
    views c[0..count];
}

int32 one_name(int32* a, int32 i) {
    requires i == 7;
    owns a[4..7];
    views a[7..i];
}
int32 two_names(int32* a, int32* q, int32 i) {
    requires a == q + 1;
    requires i == 7;
    owns a[4..7];
    views q[8..(i + 1)];
}
int32 at_most_none(int32* a, int32* e, int32 i) {
    requires e == a + 1;
    requires i <= 4;
    owns e[1..3];
    views a[4..i];
}
```

```expect
pass
```
