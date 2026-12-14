# Check a local helper against its imported contract

```c filename=test.c
int g(int x) { return x; }
int f(int x) { return g(x); }
```

```click
import "interfaces/local.interface.click";
verifying "test.c";
int32 f(int32 x) { ensures result == x; }
verify g;
```

```expect
pass
```
