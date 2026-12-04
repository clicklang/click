# A produced view can be released only once after return

```c filename=release_once.c
int *first(int *p) { return p; }
int use(int *p) { first(p); return 1; }
```

```click
verifying "release_once.c";

int32* first(int32* p) {
    views *p;
    produces view(*p);
    ensures result == p;
}

int32 use(int32* p) {
    owns *p;
    ensures result == 1;
} by {
    step_until(function.exit);
    release_view(*p);
    release_view(*p);
}
```

```expect
fail: the operand must name one directly held view
```
