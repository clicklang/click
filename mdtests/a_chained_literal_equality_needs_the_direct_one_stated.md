# A chained literal equality needs the direct one stated

The call that views a string literal through a stated pointer equality
follows one stated equality (see
`a_stated_pointer_equality_reaches_a_string_literal_view.md`). Here `s == t`
and `t` equals the literal, but nothing states `s` equals the literal, so the
call finds no view to give `snprintf`'s `%s` its length. A
`have s == chained.string_literal(0)` before the call states it.

```c filename=chained_literal_view.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int chained(char *buf, const char *s, const char *t)
{
	return snprintf(buf, 8, "%s", s);
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "chained_literal_view.c";

int32 chained(char buf[], const char *s, const char *t) {
    requires s == t and t == chained.string_literal(0);
    owns buf[0..8];
    ensures result == 2;
}
```

```expect
fail: needs a held `cstr_at` instance to give `n0` its value
```
