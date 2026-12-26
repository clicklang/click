# Automatic callback formation must retain a completion requirement

Both functions have the same C type and return zero. Only the first can
run for a caller that holds no completion.

```c filename=completion_callback.c
#include <pthread.h>
int constant(pthread_t h) { return 0; }
int collect(pthread_t h) { return pthread_join(h, 0); }
int apply(int (*f)(pthread_t), pthread_t h) { return f(h); }
int allowed(pthread_t h) { return apply(constant, h); }
int refused(pthread_t h) { return apply(collect, h); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_callback.c";

contract int32 AlwaysZero(uint64 h) {
    ensures result == 0;
}

int constant(pthread_t h) { ensures result == 0; }
int collect(pthread_t h) {
    consumes right: completion(h);
    ensures result == 0;
}

int apply(int (*f)(pthread_t), pthread_t h) {
    requires AlwaysZero(f);
    ensures result == 0;
}
int allowed(pthread_t h) { ensures result == 0; }
int refused(pthread_t h) { ensures result == 0; }
```

```expect
fail: AlwaysZero(&collect)
```
