# A call map names only parameters the callee declares

The ordinary `snprintf` interface declares `n`, not `n0`, so this call map is refused.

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
    ensures result == 0;
} by {
    step(snprintf, { n0: 0u64 });
}
```

```expect
fail: expected resource instance, got uint64 number `0u64`
```
