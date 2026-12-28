# Owned elements at 64-bit indices are separate

Element addresses repeat after 2^64 bytes, so the separation laws need both
elements within that span. A viewed or owned range is, so indices inside it
need no other bound. Byte elements need none at all.

```c filename=inside.c
int wide(unsigned long *p, unsigned long n, unsigned long i, unsigned long j) { return 0; }
int signed_wide(int *p, long n, long i, long j) { return 0; }
```

```click
verifying "inside.c";
import click::separation;

int32 wide(uint64* p, uint64 n, uint64 i, uint64 j) {
    requires i < n and j < n and i != j;
    views p[0..n];
    ensures result == 0;
} by {
    have separate(memory(p[i]), memory(p[j])) by {
        apply(separation::separate_elements(p, i, j));
        close();
    }
    have &p[i] != &p[j] by close();
    step_until(function.exit);
    close();
}

int32 signed_wide(int32* p, int64 n, int64 i, int64 j) {
    requires 0 <= i and i < n and 0 <= j and j < n and i != j;
    owns p[0..n];
    ensures result == 0;
} by {
    have &p[i] != &p[j] by {
        apply(separation::distinct_elements(p, i, j));
        close();
    }
    step_until(function.exit);
    close();
}

theorem bytes(p: uint8*, i: uint64, j: uint64) {
    requires i != j;
    ensures separate(memory(p[i]), memory(p[j])) by {
        apply(separation::separate_elements(p, i, j));
        close();
    }
}
```

```expect
pass
```
