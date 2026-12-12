# A call's parameter object names its whole memory

`first` takes `struct pair` by value, so before the call the argument `q` is
copied into the callee's parameter object, in regions of their own. The bare
`statement(3).call(first, 0).parameter(p)` is that object, as a local's name
is, so `memory(statement(3).call(first, 0).parameter(p))` is all of its
storage: one object of `struct pair`'s size at its address. The copy is a
fresh allocation, so its memory is separate from `q`'s.

```c filename=parameter_object_memory.c
struct pair { uint32 a; uint32 b; };

uint32 first(struct pair p) {
    return p.a;
}

uint32 caller(uint32 x) {
    struct pair q;
    q.a = x;
    q.b = 2;
    return first(q);
}
```

```click
verifying "parameter_object_memory.c";

uint32 first(struct pair p) {
    requires p.a <= 1000u32;
    ensures result == p.a;
}

uint32 caller(uint32 x) {
    requires x <= 1000u32;
    ensures result == x;
} by {
    step();
    step();
    step();
    step();
    step();
    have separate(memory(statement(3).call(first, 0).parameter(p)), memory(q)) by close();
    step() {
        requires statement(3).call(first, 0).parameter(p).a <= 1000u32 by close();
    }
}
```

```expect
pass
```
