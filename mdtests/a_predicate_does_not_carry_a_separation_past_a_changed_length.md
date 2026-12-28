# A predicate does not carry a separation past a changed length

`apart(v)` is proved while `i` is 0 and `vec(v)` covers no cell of `d`. After
`i = 1` it covers `d[0]`, which `v` reaches only through its first element. If
`apart(v)` were still held, `d` would be separate from itself and `f`, which
returns 1, would verify as returning 7.

```c filename=a_predicate_does_not_carry_a_separation_past_a_changed_length.c
int f(int *d) { int i; int *v[3]; i = 0; v[0] = &i; v[1] = d; v[2] = d; i = 1; return 1; }
```

```click
import click::separation;
verifying "a_predicate_does_not_carry_a_separation_past_a_changed_length.c";
resource vec(v: int32**) { owns v[0..3]; owns *(v[0]); owns (v[1])[0..*(v[0])]; }
predicate apart(v: int32**) { separate(vec(v), memory(*(v[2]))) }
theorem into(v: int32**) { requires separate(vec(v), memory(*(v[2]))); ensures apart(v) by { reveal(apart(v)); close(); } }
theorem out(v: int32**) { requires apart(v); ensures separate(vec(v), memory(*(v[2]))) by { reveal(apart(v)); close(); } }
theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }
int32 f(int32* d) {
    owns d[0..1];
    ensures result == 7;
} by {
    step(); step(); step(); step(); step(); step();
    fold(vec(v));
    have separate(vec(v), memory(*d)) by close();
    have separate(vec(v), memory(*(v[2]))) by close();
    apply(into(v));
    unfold(vec(v));
    step();
    fold(vec(v));
    apply(out(v)); have separate(vec(v), memory(*(v[2]))) by close(); have separate(vec(v), memory(*d)) by close(); observe(vec(v)); have contains(vec(v), memory(*d)) by close(); apply(separation::contains_refl(memory(*d))); apply(separation::separate_restrict(vec(v), memory(*d), memory(*d), memory(*d))); apply(ne(d, d));
    unfold(vec(v));
    step(); close();
}
```

```expect
fail: apart(v)
```
