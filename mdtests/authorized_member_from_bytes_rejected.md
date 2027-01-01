# An implicit return fold cannot mint an authorized member

The function holds all the bytes in the member body. Making a new member
still requires a checked creation under the matching authority.

```c filename=member.c
void supply(int *p) {}
```

```click
verifying "member.c";
authorized resource item(p: int32*) { owns *p; }

void supply(int32* p) {
    consumes *p;
    produces item(p);
}
```

```expect
fail: missing resource fact `owns item(p)`
```
