# A by-value struct argument's field is named by its call

`pass_pair` passes the struct `r` to `first` by value, so the call receives a
copy of `r` that the source never names. The callee's contract states the
result in terms of that copy's field. The proof context used to print that
read with an empty base, `at(statement(1).region(2).exit, .a)`. The copy is
named where it is introduced, as the call's parameter, and the fact spells
the field as `statement(1).call(first, 0).parameter(q).a`, which a proof can
write.

```c filename=a_by_value_struct_argument_field_is_named_by_its_call.c
struct pair { uint32 a; uint32 b; };
struct pair make(uint32 x) { struct pair r; r.a = x; r.b = x; return r; }
uint32 first(struct pair q) { return q.a; }
uint32 pass_pair(uint32 x) {
    struct pair r = make(x);
    uint32 z = first(r);
    return z;
}
```

```click
verifying "a_by_value_struct_argument_field_is_named_by_its_call.c";
struct pair make(uint32 x) { ensures result.a == x; ensures result.b == x; }
uint32 first(struct pair q) { ensures result == q.a; }
uint32 pass_pair(uint32 x) {
    ensures result == x + 1;
}
```

```expect
fail: result == at(statement(1).call(first, 0).entry, statement(1).call(first, 0).parameter(q).a)
```
