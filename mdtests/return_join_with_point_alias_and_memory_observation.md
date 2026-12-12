# A point alias and memory observation leave one returned continuation

```c filename=return_join_with_observation.c
int same(int x, int *p) { return x; }
```

```click
verifying "return_join_with_observation.c";

predicate good() { true }

int same(int x, int* p) {
    owns p[0..1];
    ensures good();
} by {
    step();
    if x < 0 ensuring {} then {
        let returned = function.exit;
        observe(p[0..1]);
        have good() by { reveal(good()); close(); }
    } else {
        observe(memory(p[0..1]));
        have good() by { reveal(good()); close(); }
    }
    have good() by close();
    close();
}
```

```expect
pass
```
