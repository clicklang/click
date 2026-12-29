# A pure virtual method has no body to verify

`Sink::put` is only an interface, and no override is in this source. A proof
of its contract would run an empty body, and `call` would then rest on a claim
nothing checked and nothing lists. As an `extern` contract it is a listed
assumption, which each override in the source refines
(`cpp_virtual_method_interface.md`).

```cpp filename=sink.cpp function=call profile=normal_only
struct Sink { virtual void put(int* x) noexcept = 0; };
int call(Sink& sink) noexcept { int value = 1; sink.put(&value); return value; }
```

```click
verifying "sink.cpp";

void Sink::put(int* x) {
    owns *x;
    ensures *x == old(*x);
}

int call(Sink& sink) {
    ensures result == 1;
}
```

```expect
fail: is a pure virtual method and has no body to verify; state its contract with `extern`, or write the contract on the override
```
