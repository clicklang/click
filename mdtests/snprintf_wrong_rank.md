# An unsigned long cannot satisfy %llu

The payload has the right width. The C descriptor disagrees with the
second length modifier, producing an invalid field. The bound on the
output length rejects the call.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf) { return snprintf(buf, 2, "%llu", 123UL); }
```
```click
import click::c::stdio;
import click::c::stdarg;
import click::c::string;
verifying "out.c";

int run(char buf[]) {
    owns buf[0..2];
} by {
    have stdarg::payload_matches(VarArg::Arg(CArgType::ULong, pack(123u64))) by close();
    have stdio::format_accepts(run.string_literal(0), 3u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::ULong, pack(123u64)), List<VarArg>::Nil), FormatState::Directive(0u64, 0u64, 2u64)) == false by {
        reveal(stdio::format_accepts(run.string_literal(0), 3u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::ULong, pack(123u64)), List<VarArg>::Nil), FormatState::Directive(0u64, 0u64, 2u64)));
        close();
    }
    have stdio::conversion(run.string_literal(0), 3u64, 2u64, VarArg::Arg(CArgType::ULong, pack(123u64)), 0u64, 0u64)
        == PrintField::Invalid by {
        reveal(stdio::conversion(run.string_literal(0), 3u64, 2u64, VarArg::Arg(CArgType::ULong, pack(123u64)), 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(run.string_literal(0), 4u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by close();
    have stdio::buffer_fields(run.string_literal(0), 1u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::ULong, pack(123u64)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Invalid, List<PrintField>::Nil) by close();
    have stdio::buffer_fields(run.string_literal(0), 0u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::ULong, pack(123u64)), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Invalid, List<PrintField>::Nil) by close();
    have stdio::output_size(List<PrintField>::Cons(PrintField::Invalid, List<PrintField>::Nil)) == 2147483648u64 by close();
    step(snprintf, { count: 0, lengths: List<uint64>::Nil,
        fields: List<PrintField>::Cons(PrintField::Invalid, List<PrintField>::Nil) });
}
```

```expect
fail: precondition clause 6 of `snprintf`
```
