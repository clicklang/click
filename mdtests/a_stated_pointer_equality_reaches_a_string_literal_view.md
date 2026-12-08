# A stated pointer equality reaches a string literal's view

A call whose contract views `click::c::string::cstr_at(p, _)` takes the view
from a string literal when `p` points into one (see
`a_string_literal_provides_its_c_string_view.md`). It also takes it when `p`
is a different pointer that a fact states is equal to the literal. That is
how a table entry the facts select reaches its literal: the read keeps its
written term, and the entry's literal arrives as a side equation.

The call looks up the literal by the argument's written address, in an index
of the string literals each pointer is stated equal to. It follows one stated
equality, not a chain. In `chained` the argument is equal to `t`, which is
equal to the literal, and the proof states the direct equality with `have`
before the call. Other stated equalities of the same pointer do not stop it.

```c filename=stated_literal_views.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int direct(char *buf, const char *s)
{
	return snprintf(buf, 8, "%s", s);
}

int chained(char *buf, const char *s, const char *t)
{
	return snprintf(buf, 8, "%s", s);
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "stated_literal_views.c";

int32 direct(char buf[], const char *s) {
    requires s == direct.string_literal(0);
    owns buf[0..8];
    ensures result == 2;
}

int32 chained(char buf[], const char *s, const char *t) {
    requires s == t and t == chained.string_literal(0);
    owns buf[0..8];
    ensures result == 2;
} by {
    have s == chained.string_literal(0) by { close(); }
    step();
}
```

```expect
pass
```
