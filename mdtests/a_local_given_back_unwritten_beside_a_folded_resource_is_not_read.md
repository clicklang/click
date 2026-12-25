# A local given back unwritten beside a folded resource is not read

The rejecting control for
`mdtests/a_written_local_lent_beside_a_folded_resource_stays_written.md`: the
call gives the local back with `uninitialized`.

```c filename=program.c
void w(int *q, int *z);
int f(int *z) { int x; x = 1; w(&x, z); return x; }
```
```click
verifying "program.c";
resource bufu(z: int32*) { owns uninitialized(z[0..4]); }
extern void w(int32* q, int32* z) { consumes *q; produces uninitialized(*q); owns bufu(z); }
int32 f(int32* z) { owns bufu(z); ensures result == result; }
```
```expect
fail: read of uninitialized storage
```
