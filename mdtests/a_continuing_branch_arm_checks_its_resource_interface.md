# A continuing branch arm checks its resource interface

Only the arm that falls through checks the interface. It keeps ownership
of its resource and contributes its guard fact to the continuation.

```c filename=continuing_branch_resource.c
struct cell { int value; };

int set_or_return(struct cell *p, int flag) {
    if (flag == 0) {
        return 7;
    }
    return 5;
}
```

```click
verifying "continuing_branch_resource.c";

int32 set_or_return(struct cell* p, int32 flag) {
    requires p != 0;
    owns p->value;
    ensures result == 5 or result == 7;
} by {
    branch ensuring {
        owns p->value;
        fact flag != 0;
    } {
        true => { step(); close(); }
        false => {}
    }
    have flag != 0 by close();
    step();
    close();
}
```

```expect
pass
```
