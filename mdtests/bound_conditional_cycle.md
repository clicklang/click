# A predicate cannot reenter its own instance at a larger type

```click
import click::rust::destruct;

spec enum Maybe<T> { None, Some(T) }

predicate again<A: Destruct>(x: A) { Destruct::ready(x) }
predicate growing<A: Destruct>(x: Maybe<A>) {
    again<Maybe<Maybe<A>>>(Maybe::Some(x))
}

instance<T: Destruct> Destruct<Maybe<T>> { predicate ready = growing; }
```

```expect
fail: recursive predicate `growing`
```
