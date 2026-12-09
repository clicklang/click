# The implicit tail follows a live proof join

Both arms stop at the same point. The enclosing proof runs the remaining C
from their shared continuation. To finish one arm independently, mark it
explicitly.

```c filename=probe.c
int probe(int x) {
    int y = x;
    y = 0;
    return y;
}

int probe_finish(int x) {
    int y = x;
    y = 0;
    return y;
}
```

```click
verifying "probe.c";

int probe(int x) {
    ensures result == 0;
} by {
    if x < 0 { step(); } else { step(); }
}

int probe_finish(int x) {
    ensures result == 0;
} by {
    if x < 0 { step(); finish(); } else {}
}
```

```expect
pass
```
