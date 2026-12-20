# An empty population gives a zero count for each exact member

The goal selects the member. The closer can look up the population count,
and `deduce` can use that count in its premise list.

```c filename=empty_population.c
struct pool { int checked_out; };
struct object { int value; };
void check_members(struct pool* pool, struct object* a, struct object* b, struct object* c) {}
```

```click
authorized resource item(pool: struct pool*, p: struct object*) {}
verifying "empty_population.c";
void check_members(struct pool* pool, struct object* a, struct object* b, struct object* c) {
    owns authority(item(pool, _));
    requires count(item(pool, _)) == 0;
} by {
    have count(item(pool, a)) == 0 by deduce(count(item(pool, _)) == 0);
    have 0 == count(item(pool, b)) by close();
    have count(item(pool, c)) == 0 by deduce(0 == count(item(pool, _)));
    step_until(function.exit);
}
```

```expect
pass
```
