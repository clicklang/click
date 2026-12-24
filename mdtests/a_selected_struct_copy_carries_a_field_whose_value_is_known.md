# A selected struct copy carries a field whose value is known

The true control of
`a_selected_struct_copy_carries_a_field_whose_value_is_unknown.md`: the
program itself wrote `a.b`, and the copied field has that value.

```c filename=copy.c
#include <stdbool.h>
struct s { bool b; int x; };
int f(int c) {
    struct s a; struct s b; struct s d;
    a.b = false; a.x = 1; b.b = false; b.x = 1; d.b = false; d.x = 2;
    a.b = true;
    d = c ? a : b;
    if (d.b) { return 1; }
    return 0;
}
```

```click
verifying "copy.c";

int32 f(int32 c) {
    requires c != 0;
    ensures result == 1;
}
```

```expect
pass
```
