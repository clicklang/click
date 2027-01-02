# A separation derived in the proof can exclude a counted unit

The premise names the outer resource. Only the restriction step
establishes separation of the bag itself.

```c filename=later.c
void later(int *x, int n) {}
```

```click
import click::separation;
verifying "later.c";
resource cell(x: int32*) { owns x[0..2]; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }
resource outer(x: int32*, n: int32) { owns bag(x, n); }

void later(int32* x, int32 n) {
    owns bag(x, n);
    requires separate(outer(x, n), memory(x[0..3]));
    requires contains(outer(x, n), bag(x, n));
    ensures n == 0;
} by {
    apply(separation::contains_subrange(x, 0 as int32, 3 as int32, 1 as int32, 2 as int32));
    apply(separation::separate_restrict(outer(x, n), memory(x[0..3]), bag(x, n), memory(x[1..2])));
    have separate(bag(x, n), memory(x[1..2])) by close();
    have n == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
