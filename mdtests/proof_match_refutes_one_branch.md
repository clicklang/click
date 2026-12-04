# A refuted match leaves its sibling execution path intact

The true branch excludes both constructors. The false branch still steps to
the return and proves the postcondition.

```c filename=read.c
int read(int* p, int bad) {
    if (bad != 0) {
        return *p;
    }
    return 42;
}
```

```click
verifying "read.c";

spec enum Side { Left, Right }

resource cell(p: int*) {
    field side: Side;
}

int read(int* p, int bad) {
    owns c: cell(p);
    requires bad != 0 implies c.side != Side::Left;
    requires bad != 0 implies c.side != Side::Right;
    ensures result == 42;
} by {
    branch {
        true => {
            have c.side != Side::Left;
            have c.side != Side::Right;
            match c.side {
                Side::Left => { close(); },
                Side::Right => { close(); },
            }
        }
        false => {}
    }
    step();
    close();
}
```

```expect
pass
```
