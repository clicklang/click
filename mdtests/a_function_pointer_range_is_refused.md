# A range over a function pointer is refused

A range counts cells of the type its base points to. A function pointer
points to code, which has no cells, so `memory(o->run[0..1])` names nothing
and is refused as a type error rather than reported as an internal error.
The field's own cell is `memory(o->run)`.

```c filename=function_pointer_range.c
struct ops { void (*run)(void); };
void call(const struct ops *o, int *p) { *p = 1; o->run(); }
```

```click
verifying "function_pointer_range.c";

contract void Run() { ensures 1 == 1; }

void call(const struct ops* o, int32* p) {
    views o->run;
    owns *p;
    requires Run(o->run);
    requires separate(memory(o->run[0..1]), memory(*p));
    ensures *p == 1;
}
```

```expect
fail: `o->run[0..1]` has no element type: its base does not point to an integer, float or pointer, so the range names no cells (a function pointer points to code)
```
