```c filename=out.c
void run(char *buf) { buf[0] = 2; }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

function character(args: List<VarArg>, k: uint64) -> uint8 {
    match args {
        List::Nil => 0u8,
        List::Cons(arg, rest) => match arg {
            VarArg::Int(x) => x as uint8,
            VarArg::UInt(x) => 0u8,
            VarArg::Long(x) => 0u8,
            VarArg::ULong(x) => 0u8,
            VarArg::CharPtr(p) => p[k],
        },
    }
}
void run(char buf[]) {
    owns buf[0..1];
    requires buf[0] == 1u8;
    ensures 1 == 2;
} by {
    have character(List::Cons(VarArg::CharPtr(buf as (const uint8 *)), List::Nil), 0u64) == 1u8 by { close(); }
    step_until(function.exit);
    have character(List::Cons(VarArg::CharPtr(buf as (const uint8 *)), List::Nil), 0u64) == 2u8 by { close(); }
}
```
