# A C pointer can round-trip through uintptr_t

```c filename=uintptr_round_trip.c
#include <stdint.h>

void *keep_pointer(void *p) {
    uintptr_t address = (uintptr_t)p;
    return (void *)address;
}

uintptr_t *keep_word_pointer(unsigned long *word) {
    return word;
}
```

```click
verifying "uintptr_round_trip.c";

void *keep_pointer(void *p) {
    ensures result == p;
}

uintptr_t *keep_word_pointer(unsigned long *word) {
    ensures result == word;
}
```

```expect
pass
```
