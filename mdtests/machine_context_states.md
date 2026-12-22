# A machine type context preserves the selected state

```c filename=machine_state.c
uint32 increase(uint32 x) { x = x + 1; return x; }
```

```click
verifying "machine_state.c";

uint32 increase(uint32 x) {
    ensures result == (old(x + 1) : uint32);
    ensures result == old((x + 1 : uint32));
} by {
    step();
    have x == (at(region(0).entry, x + 1) : uint32);
    have x == at(region(0).entry, (x + 1 : uint32));
    step();
}
```

```expect
pass
```
