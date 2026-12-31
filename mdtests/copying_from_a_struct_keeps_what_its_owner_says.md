# Copying from a struct keeps what its owner says

`memcpy` views its source as `uninitialized(...)`, since it may copy unwritten bytes. The caller
still holds `*s`, whose fields are written, and `o[4]` is a byte of `s->x`.

```c filename=copying_from_a_struct_keeps_what_its_owner_says.c
#include <string.h>
struct P { char c; int x; };
int f(struct P *s, struct P *t, unsigned char *o) { memcpy(t, s, 8); return o[4]; }
```

```click
verifying "copying_from_a_struct_keeps_what_its_owner_says.c";
int32 f(struct P* s, struct P* t, uint8* o) {
    requires (s as (uint8*)) == o;
    owns *s;
    owns *t;
} by {
    step();
    have defined(t->c) by { close(); }
    have defined(t->x) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
