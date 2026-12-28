# `defined(&n->rb)` of an embedded struct claims its bounds

An embedded struct's address is a member address like a scalar's. Nothing says
that `n->rb` lies in the object `n` designates.

```c filename=run.c
struct link { int left; int right; };
struct outer { int z; struct link rb; int size; };
int g(struct outer *n) { return 0; }
```

```click
verifying "run.c";

int32 g(struct outer* n) { ensures defined(&n->rb); }
```

```expect
fail: defined(&(n->rb))
```
