# a held cell does not bound a step past it

Holding `p[5]` puts `p + 6` in the object or one past its end. It says nothing
about `p + 7`.

```c filename=t.c
int f(int *p) { int *q = p + 7; return 0; }
```

```click
verifying "t.c";

int32 f(int32* p) {
    owns p[5..6];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
