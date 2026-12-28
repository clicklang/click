# Passing a right through a helper gives it no collected result

```c filename=completion_result_preserved.c
#include <pthread.h>
void *echo(void *p) { return p; }
pthread_t copy(pthread_t h) { return h; }
int run(void *p) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 1;
    return pthread_join(copy(h), 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_result_preserved.c";

void *echo(void *p) { ensures result == p; }
pthread_t copy(pthread_t h) {
    owns right: completion(h);
    ensures result == h;
}
int run(void *p) {
    ensures result == 0 or result == 1;
} by {
    step();
    let { child: pending } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    step(copy, { right: pending });
    have call(copy, 0).completion.result == p by close();
    step(pthread_join, { child: pending });
    step();
    close();
}
```

```expect
fail: has no collected return value
```
