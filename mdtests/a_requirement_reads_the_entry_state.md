# A requirement reads the entry state

A requirement holds at `function.entry`, so `at(function.entry, e)` in a
requirement is `e` itself. Only points past the entry, and call results or
parameters, are refused there
(`mdtests/a_requirement_names_no_point_of_the_body.md`).

```c filename=g.c
unsigned g(unsigned x) { return x; }
```

```click
verifying "g.c";
uint32 g(uint32 x) {
    requires at(function.entry, x) < 10u32;
    ensures result < 10u32;
}
```

```expect
pass
```
