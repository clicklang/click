# Switch branches handle unmatched selectors and default bodies

```c filename=branch_switch_no_default.c
int choose(unsigned int tag) {
    switch (tag) {
    case 0xffffffffu:
        return 2;
    }
    return 9;
}

int only_default(int tag) {
    switch (tag) {
    default:
        return 7;
    }
}
```

```click
verifying "branch_switch_no_default.c";

int choose(uint32 tag) {
    ensures tag == 4294967295u32 implies result == 2;
    ensures tag != 4294967295u32 implies result == 9;
} by {
    branch {
        4294967295 => { step(); close(); close(); }
        default => { step(); close(); close(); }
    }
}

int only_default(int tag) {
    ensures result == 7;
} by {
    branch {
        default => { step(); close(); }
    }
}
```

```expect
pass
```
