# A packed word cast at its saved read point
```c filename=packed.c
void pack(unsigned long *dst, unsigned long *seen, unsigned long *target) {
    *dst = (unsigned long)target | 1;
    *dst = 0;
}
```
```click
verifying "packed.c";
void pack(uint64 *dst, uint64 *seen, uint64 *target) {
    owns dst[0];
    requires dst == seen;
    requires aligned(target, 8);
    ensures 1 == 1;
} by {
    step();
    mark stored;
    step();
    have at(stored, ((load<uint64>(seen) & ~3) as (uint64 *))) == target by close();
    step_until(function.exit); close();
}
```
```expect
pass
```
