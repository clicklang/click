# A statement that is a contract call names its effect point

`clear(p);` is `statement(0)` and its one atomic region is the call, so
`statement(0).effect` is the call's effect point, as `call(clear, 0).effect`
is. Refusals print a post-call fact this way.

```c filename=effect.c
void clear(int *p) { *p = 0; }
void caller(int *p) { clear(p); }
```

```click
verifying "effect.c";
void clear(int32* p) {
    owns p[0..1];
    ensures p[0] == 0;
} by { step_until(function.exit); close(); }
void caller(int32* p) {
    owns p[0..1];
    ensures p[0] == 0;
} by {
    step_until(function.exit);
    have at(statement(0).effect, p[0]) == 0 by close();
    close();
}
```

```expect
pass
```
