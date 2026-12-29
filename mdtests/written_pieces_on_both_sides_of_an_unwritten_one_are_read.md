# Written pieces on both sides of an unwritten one are read

The three clauses join into one range, which keeps what each says is written.

```c filename=written_pieces_on_both_sides_of_an_unwritten_one_are_read.c
int f(unsigned char *p, unsigned char *q) { return q[0] + q[2]; }
```

```click
verifying "written_pieces_on_both_sides_of_an_unwritten_one_are_read.c";
int32 f(uint8* p, uint8* q) { requires q == p; consumes p[0..1]; consumes uninitialized(p[1..2]); consumes p[2..3]; } by { step_until(function.exit); }
```

```expect
pass
```
