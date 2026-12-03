# Generic requirement of a theorem with a native pointer parameter

A theorem's requirements use the declared type of its native parameters when
specializing a generic Click function.

```c filename=theorem_generic_pointer_requirement.c
struct cell { int value; };
```

```click
verifying "theorem_generic_pointer_requirement.c";

function starts_with<T>(xs: List<T>, value: T) -> int32 {
    match xs {
        List::Nil => 0,
        List::Cons(head, tail) => if value == head { 1 } else { 0 },
    }
}

theorem pointer_requirement(node: struct cell*) {
    requires starts_with(
        List<struct cell*>::Cons(node, List<struct cell*>::Nil), node) == 1;
    ensures true by { close(); }
}
```

```expect
pass
```
