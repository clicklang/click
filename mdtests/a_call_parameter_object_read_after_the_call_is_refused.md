# A call's parameter object read after the call is refused

`first` takes `struct pair` by value, so the call receives a copy of `q`,
named `statement(3).call(first, 0).parameter(p)`. The copy lives only while
the call runs: the postcondition, read at the function's exit, cannot read
it, and the refusal says to read it at the call's entry instead, as
`a_by_value_struct_argument_is_spelled_by_its_call_parameter.md` does.

```c filename=parameter_after_call.c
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
verifying "parameter_after_call.c";

uint32 first(struct pair p) {
    ensures result == p.a;
}

uint32 caller(uint32 x) {
    ensures result == statement(3).call(first, 0).parameter(p).a;
}
```

```expect
fail: `statement(3).call(first, 0).parameter(p)` is the object the call receives, which lives only while the call runs; read it at the call's entry, as `at(statement(3).call(first, 0).entry, ...)`
```
