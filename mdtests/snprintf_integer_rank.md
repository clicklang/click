# A truncated %llu field keeps its full length and terminator

The argument is an unsigned long long. Its three digits require more
than the two available bytes. The last byte holds the terminator.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf) { return snprintf(buf, 2, "%llu", 123ULL); }
```
```click
import click::c::stdio;
import click::c::stdarg;
import click::c::string;
verifying "out.c";

theorem three_digits(negative: Bool, v: uint64) {
    requires negative == false;
    requires stdio::decimal_length(v) == 3u64;
    ensures stdio::field_length(negative, v, 0u64) == 3u64 by {
        have stdio::number_length(negative, v) == stdio::decimal_length(v) by {
            reveal(stdio::number_length(negative, v));
            close();
        }
        reveal(stdio::field_length(negative, v, 0u64));
        rewrite(stdio::field_length(negative, v, 0u64), if stdio::number_length(negative, v) < 0u64 { 0u64 } else { stdio::number_length(negative, v) });
        rewrite(stdio::number_length(negative, v), stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), 3u64);
        close();
    }
}

int run(char buf[]) {
    owns buf[0..2];
    ensures result == 3;
    ensures buf[1] == 0;
} by {
    have stdio::decimal_length(123u64) == 3u64 by apply(stdio::decimal_length_eq_3(123u64));
    have stdio::argument_negative(VarArg::Arg(CArgType::ULongLong, pack(123u64))) == false by close();
    have stdio::argument_magnitude(VarArg::Arg(CArgType::ULongLong, pack(123u64))) == 123u64 by close();
    apply(three_digits(false, 123u64));
    have stdio::print_length(PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64)) == 3u64 by close();
    have stdio::output_size(List<PrintField>::Cons(PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64), List<PrintField>::Nil)) == 3u64 by close();
    have stdarg::payload_matches(VarArg::Arg(CArgType::ULongLong, pack(123u64))) by close();
    have stdio::conversion(run.string_literal(0), 3u64, 2u64, VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64)
        == PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64) by close();
    have stdio::buffer_fields(run.string_literal(0), 4u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by close();
    have stdio::buffer_fields(run.string_literal(0), 1u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::ULongLong, pack(123u64)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64), List<PrintField>::Nil) by close();
    have stdio::buffer_fields(run.string_literal(0), 0u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::ULongLong, pack(123u64)), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64), List<PrintField>::Nil) by close();
    step(snprintf, { count: 0, lengths: List<uint64>::Nil,
        fields: List<PrintField>::Cons(PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0u64), List<PrintField>::Nil) });
    step();
    have result == 3 by close();
    have 2u64 != 0u64 and result as uint64 >= 2u64 by close();
    have buf[2u64 - 1u64] == 0u8 by close();
    have buf[1] == 0 by close();
}
```

```expect
pass
```
