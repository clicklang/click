# A clause guarded on the result still produces initialized memory

`produces result[0..1]` hands the caller written bytes. `make` returns `malloc`
storage it never wrote, so its proof is refused under the guard as it is without
one.

```c filename=a_guard_on_the_result_does_not_excuse_unwritten_memory.c
int32* make() {
    int32* p = malloc(4);
    return p;
}
```

```click
verifying "a_guard_on_the_result_does_not_excuse_unwritten_memory.c";

int32* make() {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
```

```expect
fail: has not initialized every byte of it
```
