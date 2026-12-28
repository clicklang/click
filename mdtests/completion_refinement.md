# A callback contract cannot erase a required completion

The collector returns zero for a valid join. Its status guarantee cannot
justify calling it through an interface that admits arbitrary handles.

```c filename=completion_refinement.c
#include <pthread.h>
int collect(pthread_t h) { return pthread_join(h, 0); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_refinement.c";

int collect(pthread_t h) {
    consumes right: completion(h);
    ensures result == 0;
}

contract int32 AlwaysZero(uint64 h) {
    ensures result == 0;
}

theorem unsafe_refinement() {
    ensures AlwaysZero(&collect) by {
        reveal(AlwaysZero(&collect));
        close();
    }
}
```

```expect
fail: the target contract does not supply the resources required by the source contract
```
