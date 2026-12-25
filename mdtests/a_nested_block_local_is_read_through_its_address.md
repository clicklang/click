# A nested block local is read through its address

Inside its block the object is live. A value copied out of the block outlives
it, a pointer to an object of the enclosing block stays valid, and a second
block may declare the same name.

```c filename=block.c
int f(void) {
    int r;
    int s;
    int *q = &s;
    { int x = 5; int *p = &x; *p = 6; r = *p; s = 1; }
    { int x = 7; int *p = &x; r = r + *p; }
    return r + *q;
}
```

```click
verifying "block.c";

int32 f() {
    ensures result == 14;
}
```

```expect
pass
```
