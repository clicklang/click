# Arms that write an array at one symbolic index leave its neighbor alone

The companion of `a_join_of_constant_and_symbolic_writes_forgets_the_array.md`.
Every write here is to `g[i]`, in both arms of `both` and in the only arm that
writes in `one`, so `p[1]` keeps its entry value across the join.

```c filename=a_join_of_writes_at_one_symbolic_index_keeps_its_neighbor.c
int g[4];

int both(int c, int i)
{
	int *p = &g[i];

	if (c > 0)
		*p = 9;
	else
		*p = 2;
	return p[1];
}

int one(int c, int i)
{
	int *p = &g[i];

	if (c > 0)
		*p = 9;
	return p[1];
}
```

```click
verifying "a_join_of_writes_at_one_symbolic_index_keeps_its_neighbor.c";

int32 both(int32 c, int32 i) {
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

int32 one(int32 c, int32 i) {
    requires 0 <= i and i < 3;
    owns g[0..4];
    ensures result == old((g + i)[1]);
} by {
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => { }
    }
    step();
    close();
}
```

```expect
pass
```
