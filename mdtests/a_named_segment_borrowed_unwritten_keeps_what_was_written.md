# A borrowed `uninitialized(...)` segment keeps what its caller wrote, named or not

`owns uninitialized(*p)` promises that what the caller wrote there is still written.
`hide` may take that away, so `clear` cannot give the segment back.

```c filename=named.c
void hide(int *p);
void clear(int *p) { hide(p); }
```

```click
verifying "named.c";

extern void hide(int32* p) {
    consumes uninitialized(*p);
    produces uninitialized(*p);
}

void clear(int32* p) {
    owns cell: uninitialized(*p);
} by {
    step();
    step();
    close();
}
```

```expect
fail: the function borrows `uninitialized(p[0])`, and a call it made returned bytes of it unwritten
```
