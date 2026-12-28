# An open resource that owns nothing can be observed

`small(3)` holds only a fact, so no call can take its body while its scope is
open.

```c filename=an_open_resource_that_owns_nothing_can_be_observed.c
int f(int *s) { int a; a = *s; return a; }
```

```click
verifying "an_open_resource_that_owns_nothing_can_be_observed.c";
resource small(k: int32) { fact k < 5; }
int32 f(int32* s) { owns *s; owns small(3); } by { step(); with (small(3)) { observe(small(3)); step(); } step_until(function.exit); close(); }
```

```expect
pass
```
