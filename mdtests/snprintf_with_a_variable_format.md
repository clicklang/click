# `snprintf` accepts a variable format with a C-string view

The view proves this format is empty, so the caller can supply an empty field plan.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf, const char *fmt) { return snprintf(buf, 3, fmt); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

int run(char buf[], const char* fmt) {
    views string::cstr_at(fmt, 0u64);
    owns buf[0..3];
    ensures result == 0;
} by {
    step(snprintf, { n: 0u64, count: 0, lengths: List<uint64>::Nil, fields: List<PrintField>::Nil });
}
```

```expect
pass
```
