# A locale object is duplicated and freed

`newlocale` takes the locale it is based on when it succeeds and leaves it when
it fails, so `numeric` frees exactly one of them.

```c filename=numeric.c
#include <locale.h>
void copy(locale_t l) {
    locale_t c = duplocale(l);
    if (c != (locale_t)0) freelocale(c);
}
int numeric(locale_t base) {
    locale_t l = newlocale(LC_NUMERIC_MASK, "C", base);
    if (l == (locale_t)0) {
        freelocale(base);
        return -1;
    }
    freelocale(l);
    return 0;
}
```

```click
import click::c::locale;

verifying "numeric.c";

void copy(struct __locale_struct *l) {
    views locale::locale_object(l);
} by {
    step();
    step();
    step();
    if c != 0 {
        unfold(locale::locale_or_null(c));
        step_until(function.exit);
        close();
    } else {
        unfold(locale::locale_or_null(c));
        step_until(function.exit);
        close();
    }
}

int32 numeric(struct __locale_struct *base) {
    requires base != 0;
    consumes locale::locale_object(base);
    ensures result == 0 or result == -1;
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
pass
```
