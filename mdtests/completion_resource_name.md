# Ordinary resource names remain available with the pthread runtime

Here `completion` and `type_of` are local resource declarations. Neither
clause projects a type or requires a thread handle.

```c filename=completion_resource_name.c
#include <pthread.h>
int sum_flags(int *first, int *second) { return (*first != 0) + (*second != 0); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_resource_name.c";

resource completion(p: int32*) {
    field code: int32;
    owns *p;
    fact *p == code;
}
resource type_of(p: int32*) {
    field kind: int32;
    owns *p;
    fact *p == kind;
}
int sum_flags(int *first, int *second) {
    owns a: completion(first);
    owns b: type_of(second);
    requires a.code == 0;
    requires b.kind == 0;
    ensures result == 0;
} by {
    unfold(a);
    unfold(b);
    step();
    let b = fold(type_of(second), { kind: 0 });
    let a = fold(completion(first), { code: 0 });
    close();
}
```

```expect
pass
```
