# An unwritten piece between two written ones is not read

`p[0..1]` and `p[2..3]` are written. `p[1]` is not.

```c filename=an_unwritten_piece_between_two_written_ones_is_not_read.c
int f(unsigned char *p, unsigned char *q) { return q[1]; }
```

```click
verifying "an_unwritten_piece_between_two_written_ones_is_not_read.c";
int32 f(uint8* p, uint8* q) { requires q == p; consumes p[0..1]; consumes uninitialized(p[1..2]); consumes p[2..3]; } by { step_until(function.exit); }
```

```expect
fail: read of uninitialized storage
```
