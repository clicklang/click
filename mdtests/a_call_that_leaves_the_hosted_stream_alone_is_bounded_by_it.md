# A call that leaves the hosted stream alone is bounded by it

`take_cell` returns a cell the stream held, and `moves_out` promises that it
leaves everything else the stream holds as it was. What the call writes
therefore lies inside the resources it was given.

```c filename=take_cell.c
#include <stdio.h>

int *take_cell(FILE *file, int *count);

int main(void)
{
    FILE *file = stdout;
    int count = 0;
    take_cell(file, &count);
    return count == 1;
}
```

```click
verifying "take_cell.c";
import click::c::stdio::{stream};

resource cell(p: int32*) {
    owns *p;
}

extern int32* take_cell(FILE* file, int32* count) {
    owns out: stream(file);
    owns *count;
    moves_out cell(result);
    ensures *count == 1;
    ensures out.write_history == old(out.write_history);
}

int32 main() {
    owns out: stream(stdout);
    ensures result == 1;
    ensures out.write_history == List::Nil;
}
```

```expect
pass
```
