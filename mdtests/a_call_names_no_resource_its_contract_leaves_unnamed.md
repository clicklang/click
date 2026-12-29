# A call names no resource its contract leaves unnamed

`bind` produces a counter without naming it, so `R.resource(name)` has no name to
use.

```c filename=counter.c
void bind(int *p);

void use(int *p) {
    bind(p);
}
```

```click
verifying "counter.c";

abstract resource Counter(p: int32*);

extern void bind(int32* p) {
    consumes p[0..1];
    produces Counter(p);
}

void use(int32* p) {
    consumes p[0..1];
} by {
    step();
    have separate(statement(0).call(bind, 0).resource(c), memory(p[0..1])) by close();
}
```

```expect
fail: hands back no resource its contract names `c`
```
