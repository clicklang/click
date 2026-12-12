# `snprintf` states the result sign and terminator

For an empty format, it returns zero and writes the terminator at the first byte.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf) { return snprintf(buf, 3, ""); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

int run(char buf[]) {
    owns buf[0..3];
    ensures 0 <= result;
    ensures buf[0] == 0;
} by {
    step(snprintf, { n: 0u64, count: 0, lengths: List<uint64>::Nil, fields: List<PrintField>::Nil });
    step();
    have result == 0 by { close(); }
    have result as uint64 < 3u64 by { close(); }
    have buf[0] == 0 by { close(); }
}
```

```expect
pass
```
