# Finishing constructors leave one returned-state continuation

Only the continuing constructors owe the interface. Their proof shares
one continuation at the returned state.

```c filename=return_match_with_finishing_constructors.c
int read(int* p) { return *p; }
```

```click
verifying "return_match_with_finishing_constructors.c";

spec enum Tri<T> { Zero, One, Other(T), Variant3, Variant4 }

resource cell(p: int*) {
    field model: Tri<int32>;
    owns p[0..1];
}

int read(int* p) {
    owns c: cell(p);
    ensures result == p[0];
    ensures c.model == old(c.model);
} by {
    step_until(function.exit);
    match old(c.model) ensuring { fact old(c.model) != Tri::Zero; } {
        Tri::Zero => { finish(); have old(c.model) == Tri::Zero by close(); },
        Tri::One => { have old(c.model) != Tri::Zero by close(); },
        Tri::Other(value) => { have old(c.model) != Tri::Zero by close(); },
        Tri::Variant3 => { finish(); have old(c.model) == Tri::Variant3 by close(); },
        Tri::Variant4 => { have old(c.model) != Tri::Zero by close(); },
    }
    have old(c.model) != Tri::Zero by close();
    close();
}
```

```expect
pass
```
