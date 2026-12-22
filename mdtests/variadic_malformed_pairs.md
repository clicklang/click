# A descriptor cannot authorize a mismatched payload

```click
import click::c::stdio;
import click::c::stdarg;

theorem malformed(s: uint8*, x: int32, y: uint32) {
    ensures stdarg::payload_matches(VarArg::Arg(CArgType::Int, pack(y))) == false by close();
    ensures stdarg::well_typed(List::Cons(VarArg::Arg(CArgType::UInt, pack(y)),
        List::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List::Nil))) == false by close();
    ensures stdio::conversion(s, 0u64, 0u64, VarArg::Arg(CArgType::UInt, pack(x)), 0u64, 0u64)
        == PrintField::Invalid by close();
}
```

```expect
pass
```
