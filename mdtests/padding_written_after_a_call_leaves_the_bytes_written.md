# Padding written after a call leaves the bytes written

`f` writes each padding byte `cp` may have left unwritten, and returns all eight.

```c filename=padding_written_after_a_call_leaves_the_bytes_written.c
#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void f(unsigned char *o) { cp((struct rc *)(void *)o); o[1] = 1; o[2] = 1; o[3] = 1; }
```

```click
verifying "padding_written_after_a_call_leaves_the_bytes_written.c";
extern void cp(struct rc* d) { owns *d; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
```

```expect
pass
```
