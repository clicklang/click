# A separation of a resource is kept at the state it names

After the store, `at(function.entry, vec(n, d))` still names the resource as the
precondition describes it, so the precondition's separation proves it.

```c filename=a_separation_of_a_resource_is_kept_at_the_state_it_names.c
int f(int *n, int *d, int *slot) { *n = 2; return 1; }
```

```click
import click::separation;
verifying "a_separation_of_a_resource_is_kept_at_the_state_it_names.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(at(function.entry, vec(n, d)), memory(*slot));
} by {
    unfold(vec(n, d));
    step();
    fold(vec(n, d));
    have separate(at(statement(0).entry, vec(n, d)), memory(*slot)) by close();
    step();
    close();
}
```

```expect
pass
```
