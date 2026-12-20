# Observe both components of a slice alias

A theorem `let` binds one wide pointer. Both the claim and its proof
resolve the methods on the alias using the type of `s`.

```click
import click::rust::slice;

theorem saved_slice(s: Slice<uint8>) {
    let saved = s;
    ensures saved.len() == s.len() and saved.as_ptr() == s.as_ptr() by {
        have saved.len() == s.len() by { close(); }
        have saved.as_ptr() == s.as_ptr() by { close(); }
        close();
    }
}
```

```expect
pass
```
