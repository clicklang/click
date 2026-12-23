# Static observations use the same type at a selected state

```c filename=observed.c
uint32 increase(uint32 x) { x = x + 1; return x; }
```

```click
verifying "observed.c";

function identity<T>(x: T) -> T { x }
function first<T>(x: T, y: T) -> T { x }

uint32 increase(uint32 x) {
    ensures type_of(identity<uint32>(old(x + 1))) == type(uint32);
    ensures type_of(identity(old((x + 1 : Integer)))) == type(Integer);
    ensures type_of(first(old(x + 1), x)) == type(uint32);
    ensures result == to_integer(old(x + 1));
} by {
    step();
    have type_of(identity<uint32>(at(region(0).entry, x + 1))) == type(uint32);
    have type_of(first(x, at(region(0).entry, x + 1))) == type(uint32);
    have type_of(identity(at(region(0).entry, (x + 1 : Integer)))) == type(Integer);
    step();
}
```

```expect
pass
```
