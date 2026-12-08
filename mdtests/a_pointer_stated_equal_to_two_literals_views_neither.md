# A pointer stated equal to two literals views neither

The call that views a string literal through a stated pointer equality (see
`a_stated_pointer_equality_reaches_a_string_literal_view.md`) needs exactly
one literal stated equal to the argument. Here `s` is stated equal to both
`"k"` and `"M"`, so the call takes neither literal's view and refuses.

```c filename=two_literal_views.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int show(char *buf, const char *s)
{
	const char *k = "k";
	const char *m = "M";
	return snprintf(buf, 8, "%s", s);
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "two_literal_views.c";

int32 show(char buf[], const char *s) {
    requires s == show.string_literal(0) and s == show.string_literal(1);
    owns buf[0..8];
    ensures result == 1;
}
```

```expect
fail: needs a held `cstr_at` instance to give `n0` its value
```
