```c filename=out.c
void run(char *buf) { buf[0] = 2; }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

function first(s: uint8*) -> uint8 { s[0] }
void run(char buf[]) {
    owns buf[0..1];
    requires buf[0] == 1u8;
    ensures 1 == 2;
} by {
    have first(buf as (const uint8 *)) == 1u8 by { close(); }
    step_until(function.exit);
    have first(buf as (const uint8 *)) == 2u8 by { close(); }
}
```
