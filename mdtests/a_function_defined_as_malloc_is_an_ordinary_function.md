# A function defined as `malloc` is an ordinary function

The program's own `static` function has its own contract. No allocation rule
applies to it.

```c filename=own.c
static int malloc(int n) { return n + 1; }
int f(void) { return malloc(4); }
```

```click
verifying "own.c";

int32 malloc(int32 n) {
    requires n < 10;
    ensures result == n + 1;
}

int32 f() {
    ensures result == 5;
}
```

```expect
pass
```
