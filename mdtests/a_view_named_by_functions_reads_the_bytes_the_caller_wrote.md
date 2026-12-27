# A view named by functions reads the bytes the caller wrote

The contract names four bytes of `tmp` through `same` and `size`. The caller
wrote those four, and proves what each function returns.

```c filename=partial_view.c
int first(const unsigned char *s);

int run(void) {
    unsigned char tmp[12];
    tmp[0] = 0;
    tmp[1] = 0;
    tmp[2] = 0;
    tmp[3] = 0;
    return first(tmp);
}
```

```click
verifying "partial_view.c";

resource text(p: const uint8*, length: uint64) { owns p[0..length + 1u64]; }

function same(p: const uint8*) -> const uint8* { p }
function size(n: uint64) -> uint64 { n }

extern int32 first(const uint8* s) {
    views text(same(s), size(3u64));
    ensures result == 0;
}

int32 run() {
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    have same(tmp as (const uint8*)) == tmp as (const uint8*) by { reveal(same(tmp as (const uint8*))); close(); }
    have size(3u64) == 3u64 by { reveal(size(3u64)); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
