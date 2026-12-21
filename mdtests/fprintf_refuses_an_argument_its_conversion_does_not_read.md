# `fprintf` refuses an argument its conversion does not read

`%u` reads an `unsigned int` (C11 7.21.6.1p9), and an `int` argument is
passed with descriptor `CArgType::Int` and an `int32` payload. The `fprintf` contract requires
`click::c::stdio::format_accepts`, which is false when a conversion's
argument has another type, so the call is refused at its precondition.

```c filename=fprintf_refuses_an_argument_its_conversion_does_not_read.c
#include <stdio.h>

int report(FILE *file, int value)
{
    return fprintf(file, "%u", value);
}
```

```click
verifying "fprintf_refuses_an_argument_its_conversion_does_not_read.c";
import click::c::stdio::{stream};

int32 report(FILE* file, int32 value) {
    owns out: stream(file);
    ensures true;
}
```

```expect
fail:unproved obligation: `click::c::stdio::format_accepts("fprintf_refuses_an_argument_its_conversion_does_not_read.c"::report.string_literal(0), 0u64, (2u64 as int32), List<VarArg>::Cons(VarArg::Arg(CArgType::Int(), pack(value)), List<VarArg>::Nil()), FormatState::Text()) == true`
```
