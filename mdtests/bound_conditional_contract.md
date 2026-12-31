# A conditional instance projects the requirements of its payload's C function

The instance for a present pointer checks the precondition of `read`.
The caller separately owns the cell.

```c filename=read.c
int read(int *p) { return *p; }
int caller(int *p) { return read(p); }
```

```click
verifying "read.c";

spec enum Maybe<T> { None, Some(T) }
bound Access<T> { predicate permitted(x: T); }
instance Access<int32*> { predicate permitted = requires(read); }

predicate can_use<U: Access>(m: Maybe<U>) {
    match m {
        Maybe::None => true,
        Maybe::Some(y) => Access::permitted(y),
    }
}

instance<A: Access> Access<Maybe<A>> { predicate permitted = can_use; }

int read(int* p) {
    owns *p;
    requires *p > 0;
    ensures result == old(*p);
}

int caller(int* p) {
    owns *p;
    requires Access::permitted<Maybe<int32*>>(Maybe::Some(p));
    ensures result > 0;
} by {
    reveal(Access::permitted<Maybe<int32*>>(Maybe::Some(p)));
    have *p > 0;
    step_until(function.exit);
    have result == old(*p);
}
```

```expect
pass
```
