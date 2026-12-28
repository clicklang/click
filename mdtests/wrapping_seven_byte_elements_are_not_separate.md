# Seven-byte elements that wrap onto each other are not separate

The elements at `1317624576693539401` and at its negation are 2^64 - 2 bytes
apart. Seven bytes long, they share two addresses once addresses repeat after
2^64 bytes. One index nearer, in `nearer`, they do not meet.

```c filename=seven.c
struct seven { char b[7]; };
int nearer(struct seven *p, long i, long j) { return 0; }
int wrapping(struct seven *p, long i, long j) { return 0; }
```

```click
import click::separation;
verifying "seven.c";
int32 nearer(struct seven* p, int64 i, int64 j) {
    requires i == 1317624576693539401;
    requires j == -1317624576693539400;
    ensures result == 0;
} by {
    have separate(memory(p[i]), memory(p[j])) by {
        apply(separation::separate_elements(p, i, j));
        close();
    }
    step_until(function.exit);
    close();
}
int32 wrapping(struct seven* p, int64 i, int64 j) {
    requires i == 1317624576693539401;
    requires j == -1317624576693539401;
    ensures result == 0;
} by {
    have separate(memory(p[i]), memory(p[j])) by {
        apply(separation::separate_elements(p, i, j));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: in wrapping
```
