# Arms that write an array at a constant and at a symbolic index

One arm writes `g[2]` and the other writes `g[i]`. When `i` is 1, `p[1]` is
`g[2]`, so the first arm changed the element the function returns. The join
must not call `p[1]` unchanged because it lies apart from `g[i]`.

```c filename=a_join_of_constant_and_symbolic_writes_forgets_the_array.c
int g[4];

int pick(int c, int i)
{
	int *p = &g[i];

	if (c > 0)
		g[2] = 9;
	else
		*p = 2;
	return p[1];
}
```

```click
verifying "a_join_of_constant_and_symbolic_writes_forgets_the_array.c";

int32 pick(int32 c, int32 i) {
    requires 0 <= i and i < 3;
    owns g[0..4];
    ensures result == old((g + i)[1]);
} by {
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => { step(); }
    }
    step();
    close();
}
```

```expect
fail: `ensures result == old((g + i)[1])` failed
```
