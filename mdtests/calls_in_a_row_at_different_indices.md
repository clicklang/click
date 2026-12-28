# calls in a row at different indices

A call on `a + i` borrows one element and gives it back. The caller's array is
then whole again, so the next statement can use any other element: another
call, a plain read or a plain write. The same holds for an element that was
only viewed, for part of a struct, and for an `unsigned long` index.

```c filename=calls_in_a_row_at_different_indices.c
struct pair { int left; int right; };

void put(int *cell) { *cell = 1; }
int get(const int *cell) { return *cell; }
void reset(struct pair *cell) { cell->left = 0; cell->right = 0; }

int ints(int *a, int i, int j, int n) {
    put(a + i);
    put(a + j);
    put(a);
    a[j] = 2;
    put(a + i);
    return a[j];
}

int views(int *a, int i, int j, int n) {
    int first = get(a + i);
    put(a + j);
    int second = get(a + 1);
    return get(a + j);
}

void parts(struct pair *a, int i, int j, int n) {
    put(&a[i].left);
    reset(a + j);
    int seen = get(&a[i].right);
    put(&a[j].right);
}

void wide(int *a, unsigned long i, unsigned long j, unsigned long n) {
    put(a + i);
    int seen = get(a + j);
    put(a + j);
    a[i] = 2;
}
```

```click
verifying "calls_in_a_row_at_different_indices.c";

void put(int32 *cell) { owns cell[0..1]; }
int32 get(const int32 *cell) { views cell[0..1]; }
void reset(struct pair *cell) { owns *cell; }

int32 ints(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    owns a[0..n];
}

int32 views(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires 1 < n;
    owns a[0..n];
}

void parts(struct pair *a, int32 i, int32 j, int32 n) {
    requires aligned(a, 4);
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    owns a[0..n];
}

void wide(int32 *a, uint64 i, uint64 j, uint64 n) {
    requires i < n;
    requires j < n;
    requires n < 1000u64;
    owns a[0u64..n];
}
```

```expect
pass
```
