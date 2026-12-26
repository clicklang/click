# A callback needs the declared bound even for an unused operation

A compatible function pointer gives no evidence for a logical bound.
There is an instance for a signed argument only.

```click
bound Writable<T> {}
instance Writable<int32> {}
contract void Set<T: Writable>(T* p, T x) {
    owns *p;
    ensures *p == x;
}
contract void Use(void (*method)(uint32*, uint32)) {
    requires Set<uint32>(method);
}
```

```expect
fail: no instance of `Writable`
```
