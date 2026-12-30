# A returned control that owns its authority is refused with a reason

The authority made for the new block cannot be returned to the caller. With an
`ensures` in the contract, this is the same refusal as without one, not an
internal error.

```c filename=t.c
#include <stdlib.h>
int *make(void) {
    int *r = malloc(sizeof(int));
    if (r == 0) { return 0; }
    return r;
}
```

```click
authorized resource ticket(pool: int32*) {}

resource control(pool: int32*) {
    owns allocation(pool, sizeof(int32));
    owns uninitialized(*pool);
    owns authority(ticket(pool));
}

verifying "t.c";

int32* make() {
    if result != 0 { produces control(result); }
    ensures result == result;
} by {
    step(); step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    create(authority(ticket(r)));
    fold(control(r));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not expand the resources held at return
```
