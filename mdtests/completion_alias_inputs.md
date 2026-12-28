# Copying a handle cannot supply two exclusive inputs

The callee can assume both rights. Its caller has one, even when the two formal arguments receive the same word.

```c filename=completion_alias_inputs.c
#include <pthread.h>
void both(pthread_t a, pthread_t b) {}
void once(pthread_t h) { both(h, h); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_alias_inputs.c";

void both(pthread_t a, pthread_t b) {
    owns completion(a);
    owns completion(b);
}

void once(pthread_t h) {
    owns completion(h);
} by {
    step();
}
```

```expect
fail: duplicate resource fact `owns completion(h)`
```
