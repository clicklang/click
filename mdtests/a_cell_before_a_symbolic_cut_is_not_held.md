# A cell before a symbolic cut is not held

The call keeps `a[0..i]` and gives back `a[i..5]`. `a[2]` is in what it gave
back only when `i <= 2`, which nothing says.

```c filename=t.c
void take_front(int *cells, int count, int at);

int f(int *a, int i) {
    take_front(a, 5, i);
    return a[2] == 3;
}
```

```click
verifying "t.c";

extern void take_front(int32* cells, int32 count, int32 at) {
    requires 0 <= at and at <= count;
    consumes cells[0..count];
    produces cells[at..count];
}

int32 f(int32* a, int32 i) {
    requires 0 <= i and i <= 3;
    consumes a[0..5];
}
```

```expect
fail: missing resource fact `views a[2]`
```
