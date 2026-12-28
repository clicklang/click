# A slice must stay inside the equal interval

```click
import click::bytes;

theorem too_wide(a: uint8[], b: uint8[]) {
    requires representation(a[0..1]) == representation(b[0..1]);
    ensures representation(a[0..2]) == representation(b[0..2]) by {
        apply(bytes::representation_slice(a, b, 0u64, 1u64, 0u64, 2u64));
        close();
    }
}
```

```expect
fail: requirement 3 `end <= hi`
```
