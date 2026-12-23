# An imported generic call can type an otherwise ambiguous constructor

```click
import click::list;

theorem lists<T>(xs: List<T>) {
    ensures list::append<T>(List::Nil, xs) == xs by {
        apply(list::append_left_identity<T>(xs));
        close();
    }
    ensures list::append<uint32>(List::Nil, List::Nil) == List<uint32>::Nil by {
        reveal(list::append<uint32>(List::Nil, List::Nil));
        close();
    }
}
```

```expect
pass
```
