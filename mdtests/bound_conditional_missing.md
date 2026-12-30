# An unconditional implementation still needs its instance premises

```click
import click::rust::destruct;

spec enum Maybe<T> { None, Some(T) }
predicate always<U>(x: Maybe<U>) { true }
instance<T: Destruct> Destruct<Maybe<T>> { predicate ready = always; }

theorem empty<A>() {
    ensures Destruct::ready<Maybe<A>>(Maybe::None) by {
        reveal(Destruct::ready<Maybe<A>>(Maybe::None));
        close();
    }
}
```

```expect
fail: requires the bound `A: Destruct`
```
