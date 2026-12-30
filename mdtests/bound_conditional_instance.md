# A generic instance carries the element's evidence through each constructor

```click
import click::rust::destruct;

spec enum Maybe<T> { None, Some(T) }
spec enum Flag { Pending, Done }
predicate done(x: Flag) { x == Flag::Done }
instance Destruct<Flag> { predicate ready = done; }

predicate maybe_ready<U: Destruct>(item: Maybe<U>) {
    match item {
        Maybe::None => true,
        Maybe::Some(x) => Destruct::ready(x),
    }
}

instance<T: Destruct> Destruct<Maybe<T>> {
    predicate ready = maybe_ready;
}

theorem wrap<A: Destruct>(x: A) {
    requires Destruct::ready(x);
    ensures Destruct::ready<Maybe<A>>(Maybe::Some(x)) by {
        reveal(Destruct::ready<Maybe<A>>(Maybe::Some(x)));
        close();
    }
}

theorem nested(x: Flag) {
    requires done(x);
    ensures Destruct::ready<Maybe<Maybe<Flag>>>(Maybe::Some(Maybe::Some(x))) by {
        apply(wrap(x));
        apply(wrap<Maybe<Flag>>(Maybe::Some(x)));
        close();
    }
}

theorem empty() {
    ensures Destruct::ready<Maybe<Flag>>(Maybe::None) by {
        reveal(Destruct::ready<Maybe<Flag>>(Maybe::None));
        close();
    }
}
```

```expect
pass
```
