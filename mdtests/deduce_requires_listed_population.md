# An unlisted empty population cannot discharge deduce

```c filename=empty_population.c
struct pool { int checked_out; };
struct object { int value; };
void check_members(struct pool* pool, struct object* a) {}
```

```click
authorized resource item(pool: struct pool*, p: struct object*) {}
verifying "empty_population.c";
void check_members(struct pool* pool, struct object* a) {
    owns authority(item(pool, _));
    requires count(item(pool, _)) == 0;
} by {
    have count(item(pool, a)) == 0 by deduce();
    step_until(function.exit);
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
