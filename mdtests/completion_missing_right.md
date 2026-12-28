# Copying an arbitrary handle cannot establish a preserving precondition

The body of `forward` needs no ownership to copy an integer. Its contract
does require the caller to hold the corresponding completion, even if the
proof leaves that selection implicit.

```c filename=completion_missing_right.c
#include <pthread.h>
pthread_t forward(pthread_t h) { return h; }
pthread_t copy_handle(pthread_t h) { return forward(h); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_missing_right.c";

pthread_t forward(pthread_t h) {
    owns right: completion(h);
    ensures result == h;
}
pthread_t copy_handle(pthread_t h) {
    ensures result == h;
} by {
    step();
}
```

```expect
fail: no live completion right for this handle
```
