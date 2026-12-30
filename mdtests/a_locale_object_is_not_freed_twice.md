# A locale object is not freed twice

`newlocale` took `base` when it succeeded.

```c filename=numeric.c
#include <locale.h>
void numeric(locale_t base) {
    locale_t l = newlocale(LC_NUMERIC_MASK, "C", base);
    if (l != (locale_t)0) freelocale(l);
    freelocale(base);
}
```

```click
import click::c::locale;

verifying "numeric.c";

void numeric(struct __locale_struct *base) {
    requires base != 0;
    consumes locale::locale_object(base);
} by {
    fold(locale::locale_or_null(base));
    step();
    step();
    step();
    if l == 0 {
        unfold(locale::locale_or_null(l));
        unfold(locale::base_after(base, l));
        unfold(locale::locale_or_null(base));
        step_until(function.exit);
        close();
    } else {
        unfold(locale::locale_or_null(l));
        unfold(locale::base_after(base, l));
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: missing resource fact `owns locale_object(base)`
```
