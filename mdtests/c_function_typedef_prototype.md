# A function typedef declares a callback before its definition

```c filename=prototype.c
typedef int (unary)(int value);
static unary identity;
unary run;

int run(int x) {
    unary *callback = &identity;
    return callback(x);
}

static int identity(int x) { return x; }
```

```click
verifying "prototype.c";

int run(int x) {
    ensures result == x;
}

int identity(int x) {
    ensures result == x;
}
```

```expect
pass
```
