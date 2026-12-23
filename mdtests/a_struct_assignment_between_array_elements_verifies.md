# A struct assignment between array elements verifies

Two elements of one array are the same or apart, whatever their indexes, and
so are two fields of such elements.

```c filename=array.c
struct s { char a; int b; };
struct outer { int n; struct s x; struct s y; };
void elements(struct s *p, int i, int j) {
    *(p + i) = *(p + j);
}
void swap(struct s *p, int i, int j) {
    struct s t;
    t = *(p + i);
    *(p + i) = *(p + j);
    *(p + j) = t;
}
void shift(struct s *p, int n) {
    int i;
    for (i = 1; i < n; i++) {
        *(p + i) = *(p + (i - 1));
    }
}
void fields(struct outer *p, int i, int j) {
    (p + i)->x = (p + j)->y;
}
void equal_arrays(struct s *p, struct s *q, int i, int j) {
    *(p + i) = *(q + j);
}
```

```click
verifying "array.c";
void elements(struct s* p, int32 i, int32 j) {
    requires 0 <= i and i < 10 and 0 <= j and j < 10;
    owns p[0..10];
}
void swap(struct s* p, int32 i, int32 j) {
    requires 0 <= i and i < 10 and 0 <= j and j < 10;
    owns p[0..10];
}
void shift(struct s* p, int32 n) {
    requires 1 <= n and n <= 10;
    owns p[0..n];
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 1 <= i;
        invariant i <= n;
    }
}
void fields(struct outer* p, int32 i, int32 j) {
    requires 0 <= i and i < 10 and 0 <= j and j < 10;
    owns p[0..10];
}
void equal_arrays(struct s* p, struct s* q, int32 i, int32 j) {
    requires p == q;
    requires 0 <= i and i < 10 and 0 <= j and j < 10;
    owns p[0..10];
}
```

```expect
pass
```
