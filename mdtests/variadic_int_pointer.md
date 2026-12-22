# A user variadic contract recovers the first int pointer

```c filename=variadic_int_pointer.c
int *pick(int count, ...);
int *run(int *p, const int *q) {
    return pick(2, p, q);
}
```

```click
verifying "variadic_int_pointer.c";
function first_pointer(args: List<VarArg>) -> int32* {
    match args {
        List::Nil => 0,
        List::Cons(head, tail) => match head {
            VarArg::Arg(kind, payload) => match payload {
                pack<int32*>(p) => if kind == CArgType::IntPtr { p } else { 0 },
                _ => 0,
            },
        },
    }
}

extern int32* pick(int32 count, ...args) {
    ensures result == first_pointer(args);
}

int32* run(int32* p, const int32* q) {
    ensures result == p by {
        step_until(function.exit);
        have first_pointer(List::Cons(VarArg::Arg(CArgType::IntPtr, pack(p)),
                List::Cons(VarArg::Arg(CArgType::ConstIntPtr, pack(q)), List::Nil))) == p by { close(); }
        close();
    }
}
```

```expect
pass
```
