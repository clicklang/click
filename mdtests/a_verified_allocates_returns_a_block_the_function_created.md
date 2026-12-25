# A verified `allocates` returns a block the function created

Each function returns a new block: one a call allocated, one read back through an
alias, one that replaces a freed allocation, and `malloc`'s own nullable result.

```c filename=a_verified_allocates_returns_a_block_the_function_created.c
int32* fresh_int(void);
int32* identity(int32* p) { return p; }
int32* one() { int32* q = fresh_int(); q[0] = 1; return q; }
int32* two() { int32* q = fresh_int(); int32* z = identity(q); return z; }
int32* swap(int32* p) { free(p); int32* q = fresh_int(); return q; }
int32* maybe() { int32* q = malloc(4); return q; }
int32* thru() { int32* q = one(); return q; }
```

```click
verifying "a_verified_allocates_returns_a_block_the_function_created.c";

extern int32* fresh_int() {
    allocates(result, 4);
    produces *result;
    ensures result != 0;
}

int32* identity(int32* p) {
    ensures result == p;
}

int32* one() {
    allocates(result, 4);
    produces *result;
    ensures *result == 1;
}

int32* two() {
    allocates(result, 4);
    produces *result;
}

int32* swap(int32* p) {
    consumes allocation(p, 4);
    consumes *p;
    allocates(result, 4);
    produces *result;
}

int32* maybe() {
    if result != 0 {
        allocates(result, 4);
        produces uninitialized(result[0..1]);
    }
}

int32* thru() {
    allocates(result, 4);
    produces *result;
    ensures *result == 1;
}
```

```expect
pass
```
