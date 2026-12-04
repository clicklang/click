# An exhaustive match can refute the execution path

The match checks the contradiction for each constructor. With no surviving
arm, the path has no execution suffix or join obligations.

```c filename=read.c
int read(int* p) { return *p; }
```

```click checked-only
verifying "read.c";

spec enum Side { Left, Right }

resource cell(p: int*) {
    field side: Side;
}

int read(int* p) {
    owns c: cell(p);
    requires c.side != Side::Left;
    requires c.side != Side::Right;
    ensures result == 42;
} by {
    match c.side ensuring { fact false; } {
        Side::Left => { close(); },
        Side::Right => { close(); },
    }
}

termination by {
    check_termination_local("read");
    check_termination_component("read", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
