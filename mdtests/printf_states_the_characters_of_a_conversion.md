# `printf` states the characters of a conversion

`printf("%d\n", count)` writes the characters `argument_output` gives for the
`int` argument in a field of no width, then a newline. `close()` evaluates
`format_output` over the literal format one level at a time; the conversion
reads its field width, here of no digits, with `field_width`.

```c filename=printf_states_the_characters_of_a_conversion.c
#include <stdio.h>

int report(int count)
{
    return printf("%d\n", count);
}
```

```click
verifying "printf_states_the_characters_of_a_conversion.c";
import click::c::stdio::{stream, format_output, argument_output, field_width};

int32 report(int32 count) {
    owns out: stream(stdout);
    ensures out.write_history == List::Cons(
        WriteAttempt::Attempt(list::append(argument_output(VarArg::Arg(CArgType::Int, pack(count)), 0u64, 0u64), b"\n"), result),
        old(out.write_history));
} by {
    step();
    have format_output(report.string_literal(0), 0u64, 3, List::Cons(VarArg::Arg(CArgType::Int, pack(count)), List<VarArg>::Nil), FormatState::Text)
        == list::append(argument_output(VarArg::Arg(CArgType::Int, pack(count)), field_width(report.string_literal(0), 1u64, 0), 0u64), b"\n") by close();
    have field_width(report.string_literal(0), 1u64, 0) == 0u64 by {
        reveal(field_width(report.string_literal(0), 1u64, 0));
        close();
    }
}
```

```expect
pass
```
