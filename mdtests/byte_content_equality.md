# Content equality

```c filename=test.c
int32 probe() {
    uint8 *a = "abc";
    uint8 *b = "abc";
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
import click::bytes;
import click::rust::str;
verifying "test.c";
theorem same_text(a: Str, b: Str) {
    requires bytes::same_content(str::as_ptr(a), str::len(a), str::as_ptr(b), str::len(b));
    ensures str::equal(a, b) by {
        reveal(str::equal(a, b));
        close();
    }
}

theorem same_length(a: Str, b: Str) {
    requires str::equal(a, b);
    ensures str::len(a) == str::len(b) by {
        reveal(str::equal(a, b));
        apply(bytes::same_content_length(str::as_ptr(a), str::len(a), str::as_ptr(b), str::len(b)));
    }
}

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
pass
```
