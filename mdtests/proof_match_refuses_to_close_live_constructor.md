# A live constructor keeps its execution obligations

Only the left arm is contradictory. The right arm must still verify the
function body and its postcondition.

```c filename=read.c
int read(int* p) { return *p; }
```

```click
verifying "read.c";

spec enum Side { Left, Right }

resource cell(p: int*) {
    field side: Side;
}

int read(int* p) {
    owns c: cell(p);
    requires c.side != Side::Left;
    ensures result == 42;
} by {
    match c.side ensuring { fact false; } {
        Side::Left => { close(); },
        Side::Right => { close(); },
    }
}
```

```expect
fail: execution has not reached the function exit
```
