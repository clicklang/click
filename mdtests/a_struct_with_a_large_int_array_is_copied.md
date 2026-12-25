# A struct with a large int array is copied

The array is one mebibyte. The copy takes it as one range, and an element read
from the copy is the source's.

```c filename=copy.c
struct table { int items[262144]; };
struct table shared;
int f(void) {
    struct table own;
    own = shared;
    return own.items[200000] == shared.items[200000];
}
```

```click
verifying "copy.c";

int32 f() {
    ensures result == 1;
}
```

```expect
pass
```
