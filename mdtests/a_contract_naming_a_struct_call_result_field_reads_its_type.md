# A contract naming a field of a struct call result reads its type

A contract is elaborated before the body runs, so the field
`statement(0).call(make, 0).result.value` is typed from the program's
layout of `struct box`, and read at the call's exit.

```c filename=struct_call_result_field.c
struct box { int32 value; };
struct box make(int32 value) { struct box out = {value}; return out; }
int32 read(int32 value) { return make(value).value; }
```

```click
verifying "struct_call_result_field.c";
struct box make(int32 value) { ensures result.value == value; }
int32 read(int32 value) { ensures result == statement(0).call(make, 0).result.value; }
```

```expect
pass
```
