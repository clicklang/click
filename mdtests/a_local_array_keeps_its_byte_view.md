# A local array keeps its byte view when a pointer equality is replayed

```c filename=out.c
void run(void) { char tmp[1]; tmp[0] = 0; }
```
```click
import click::c::stdarg;
verifying "out.c";
function string_arg(args: List<VarArg>, i: int32) -> uint8* {
    match args {
        List::Nil => 0,
        List::Cons(arg, rest) => match arg {
            VarArg::Arg(kind, payload) =>
                if kind == CArgType::CharPtr or kind == CArgType::ConstCharPtr {
                    match payload {
                        pack<uint8*>(p) => p,
                        _ => 0,
                    }
                } else { 0 },
        },
    }
}
function string_size(lengths: List<uint64>, i: int32) -> uint64 decreases i {
    match lengths {
        List::Nil => 0u64,
        List::Cons(n, rest) => if i > 0 { string_size(rest, i - 1) } else { n },
    }
}

void run() {
    ensures true;
} by {
    step();
    step();
    have string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0) == tmp as (const uint8 *) by { close(); }
    have string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[0u64] == 0u8 by { close(); }
    have string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) == 0u64 by { close(); }
    have string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0)] == 0u8 by { close(); }
    have tmp[string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0)] == 0u8 by { close(); }
}
```

```expect
pass
```
