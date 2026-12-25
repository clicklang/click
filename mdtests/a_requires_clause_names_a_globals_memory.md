# A `requires` clause names a global's memory

A `separate` or `viewable` clause may name the memory of a global or static
object. A function's summary is lowered before its entry binds those objects, so there
only the declarations give the element width the range steps by.

```c filename=main.c
static int hidden;
int shared;

int set_both(int *out) {
    *out = 1;
    hidden = 2;
    shared = 3;
    return *out;
}

int read_shared(void) { return shared; }
```

```click
verifying "main.c";

int32 set_both(int32* out) {
    owns *out;
    owns hidden;
    owns shared;
    requires separate(memory(*out), memory(hidden));
    requires separate(memory(*out), memory((&shared)[0..1]));
    ensures result == 1;
}

int32 read_shared() {
    views shared;
    requires viewable(memory(shared));
    ensures result == shared;
}
```

```expect
pass
```
