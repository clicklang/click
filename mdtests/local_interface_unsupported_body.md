# Trust a helper containing a GNU C computed goto

The skipped body includes nested braces and a brace inside a string literal.
The caller after it still needs a proof.

```c filename=test.c
int g(int x) {
    void *addr = &&done;
    if (x) { (void)"}"; }
    goto *addr;
done:
    return x;
}
int f(int x) { return g(x); }
```

```click
import "interfaces/local.interface.click";
verifying "test.c";
int32 f(int32 x) { ensures result == x; }
```

```expect
pass
```
