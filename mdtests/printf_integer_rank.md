# printf checks each 64-bit rank after resolving typedefs

```c filename=printf_integer_rank.c
#include <stdio.h>
typedef long long counter;
int report(long a, counter b, unsigned long c, unsigned long long d) {
    return printf("%ld %lld %lu %llu", a, b, c, d);
}
```

```click
verifying "printf_integer_rank.c";
import click::c::stdio::{stream, argument_negative, argument_magnitude};

// The absolute value of the least signed payload needs an unsigned word.
theorem integer_limits() {
    ensures argument_negative(VarArg::Arg(CArgType::LongLong, pack(-9223372036854775808i64))) by close();
    ensures argument_magnitude(VarArg::Arg(CArgType::LongLong, pack(-9223372036854775808i64)))
        == 9223372036854775808u64 by close();
    ensures argument_magnitude(VarArg::Arg(CArgType::ULong, pack(18446744073709551615u64)))
        == 18446744073709551615u64 by close();
}

int32 report(long a, long long b, unsigned long c, unsigned long long d) {
    owns out: stream(stdout);
} by {
    step_until(statement(0).call(printf, 0).entry);
    step(printf);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
