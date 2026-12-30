# A call names no resource before it runs

Before `bind` runs there is no counter for `R.resource(c)` to name.

```c filename=counter.c
void bind(int *p);

void use(int *p) {
    bind(p);
}
```

```click
verifying "counter.c";

abstract resource Counter(p: int32*) {
    field count: int32;
}

extern void bind(int32* p) {
    consumes p[0..1];
    produces c: Counter(p);
}

void use(int32* p) {
    consumes p[0..1];
} by {
    have separate(statement(0).call(bind, 0).resource(c), memory(p[0..1])) by close();
}
```

```expect
fail: hands back no resource its contract names `c`
```
