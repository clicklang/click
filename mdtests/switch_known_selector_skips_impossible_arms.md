# Only the selected case owes the switch interface

```c filename=selected.c
int selected(int tag) {
    switch (tag) {
    case 0: break;
    case 1: return 7;
    default: return 8;
    }
    return 5;
}
```

```click
verifying "selected.c";

int selected(int tag) {
    requires tag == 0;
    ensures result == 5;
} by {
    branch ensuring { fact tag == 0; } {
        0 => { step(); }
        1 => {}
        default => {}
    }
    step();
    close();
}
```

```expect
pass
```
