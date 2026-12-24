# The first statement can pass a parameter's address

`&k` is available to a proof before the first statement runs, as it is after
any other statement. A callee's requirement about that address can be proved
there, both implicitly and with an explicit `have`. `written` passes 0, which
leaves the requirement open; with 8 its guard is false and nothing is owed.

```c filename=address.c
void use(int *d, unsigned long n);

int implication(int k) {
    use(&k, 8);
    return 1;
}

int written(int k) {
    use(&k, 0);
    return 1;
}
```

```c filename=read.c
void inspect(int *d, unsigned long n);

int read(int k) {
    inspect(&k, 8);
    return 1;
}
```

```click
verifying "address.c";
verifying "read.c";

extern void use(int32* d, uint64 n) {
    requires n == 0u64 implies d != 0;
    ensures 0 == 0;
}

extern void inspect(int32* d, uint64 n) {
    requires n == 8u64 implies *d == 5;
    ensures 0 == 0;
}

int32 implication(int32 k) {
    ensures result == 1;
}

int32 written(int32 k) {
    ensures result == 1;
} by {
    have &k != 0 by { close(); }
    step() by { close(); }
    step();
    close();
}

int32 read(int32 k) {
    requires k == 5;
    ensures result == 1;
}
```

```expect
pass
```
