# A step below one of many stated positions names it

The contract states twelve positions of one block. Checking a step tries only
a few of them, so the step alone does not find `a0`, the one that bounds `i`.
The theorem names the two positions, and `apply` gives it that one.
`a_step_between_one_of_several_stated_positions.md` has few enough to need no
theorem.

```c filename=a_step_below_one_of_many_stated_positions_names_it.c
int f(int *p, int i, int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7, int a8, int a9, int a10, int a11) { unsigned char *q = (unsigned char *)(void *)p; unsigned char *r = q + i; return 0; }
```

```click
verifying "a_step_below_one_of_many_stated_positions_names_it.c";
theorem below(p: int32*, i: int32, c: int32) {
    requires 0 <= i; requires i <= c;
    requires defined((p as (uint8*)) + c);
    ensures defined((p as (uint8*)) + i) by { close(); }
}
int32 f(int32* p, int32 i, int32 a0, int32 a1, int32 a2, int32 a3, int32 a4, int32 a5, int32 a6, int32 a7, int32 a8, int32 a9, int32 a10, int32 a11) {
    requires 0 <= a0; requires a0 <= 1000; requires defined((p as (uint8*)) + a0);
    requires 0 <= a1; requires a1 <= 1000; requires defined((p as (uint8*)) + a1);
    requires 0 <= a2; requires a2 <= 1000; requires defined((p as (uint8*)) + a2);
    requires 0 <= a3; requires a3 <= 1000; requires defined((p as (uint8*)) + a3);
    requires 0 <= a4; requires a4 <= 1000; requires defined((p as (uint8*)) + a4);
    requires 0 <= a5; requires a5 <= 1000; requires defined((p as (uint8*)) + a5);
    requires 0 <= a6; requires a6 <= 1000; requires defined((p as (uint8*)) + a6);
    requires 0 <= a7; requires a7 <= 1000; requires defined((p as (uint8*)) + a7);
    requires 0 <= a8; requires a8 <= 1000; requires defined((p as (uint8*)) + a8);
    requires 0 <= a9; requires a9 <= 1000; requires defined((p as (uint8*)) + a9);
    requires 0 <= a10; requires a10 <= 1000; requires defined((p as (uint8*)) + a10);
    requires 0 <= a11; requires a11 <= 1000; requires defined((p as (uint8*)) + a11);
    requires 0 <= i; requires i <= a0;
    ensures result == 0;
} by {
    have defined((p as (uint8*)) + i) by apply(below(p, i, a0));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
