# `printf` refuses a conversion it does not model

Click models `printf` formats of ordinary characters, `%%`, and the integer
conversions `%d`, `%i` and `%u`. Its contract requires
`click::c::stdio::format_accepts` of the format, which is false for `%x`, so
the call is refused at its precondition.

```c filename=printf_refuses_a_conversion_it_does_not_model.c
#include <stdio.h>

int report(unsigned int value)
{
    return printf("%x", value);
}
```

```click
verifying "printf_refuses_a_conversion_it_does_not_model.c";
import click::c::stdio::{stream};

int32 report(uint32 value) {
    owns out: stream(stdout);
    ensures true;
}
```

```expect
fail:unproved obligation: `click::c::stdio::format_accepts(
```
