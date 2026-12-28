# A local viewed in part, under another name for it, stays whole

`first` views one byte of the twelve `tmp` holds, and its contract names that
byte by functions of its arguments, as `snprintf`'s names a string by
`string_arg(args, i)` and `string_size(lengths, i)`. After the call the caller owns all of `tmp` again, so
the lifetime of `tmp` can end.

```c filename=partial_view.c
int first(const unsigned char *s);

int run(void) {
    unsigned char tmp[12];
    tmp[0] = 0;
    return first(tmp);
}
```

```click
verifying "partial_view.c";

resource text(p: const uint8*, length: uint64) { owns p[0..length + 1u64]; }

function same(p: const uint8*) -> const uint8* { p }
function size(n: uint64) -> uint64 { n }

extern int32 first(const uint8* s) {
    views text(same(s), size(0u64));
    ensures result == 0;
}

int32 run() {
    ensures result == 0;
} by {
    step();
    step();
    have same(tmp as (const uint8*)) == tmp as (const uint8*) by { reveal(same(tmp as (const uint8*))); close(); }
    have size(0u64) == 0u64 by { reveal(size(0u64)); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
