# Content equality leaves the addresses of two literals undecided

```c filename=test.c
int32 probe() {
    uint8 *a = "abc";
    uint8 *b = "abc";
    return a == b;
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
import click::bytes;
verifying "test.c";
int32 probe() {
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    have bytes::same_content(a, 3u64, b, 3u64) by {
        reveal(bytes::same_content(a, 3u64, b, 3u64));
        reveal(bytes::equal(a, 0u64, b, 0u64, 3u64));
        close();
    }
}
```

```expect
fail: unclosed goal
```
