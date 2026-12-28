# A `defined` invariant kept by `finish()` covers only its own bytes

The loop fills memory that starts uninitialized, so the invariant is the only
source of the bytes' `defined` facts. It says nothing about `p[i]`, which the
loop never writes. The passing form is
[`loop_otherwise_finish_keeps_a_defined_invariant.md`](loop_otherwise_finish_keeps_a_defined_invariant.md).

```c filename=fill_defined.c
int fill(unsigned char *p, unsigned long n) {
    unsigned long i = 0;
    while (i < n) {
        p[i] = 7;
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "fill_defined.c";
import click::integer;
import click::separation;

int32 fill(uint8* p, uint64 n) {
    requires n <= 100u64;
    owns uninitialized(p[0u64..n + 1u64]);
    ensures result == 0;
} by {
    step();
    step();
    have forall (j: uint64) { j < i implies defined(p[j]) } by {
        intro() { intro() { have not (j < 0u64) by { close(); } close(); } }
    }
    loop {
        decreases to_integer(n) - to_integer(i);
        owns p[0u64..n + 1u64];
        invariant i <= n;
        invariant forall (j: uint64) { j < i implies defined(p[j]) };
        maintain by {
            step();
            step();
            step_until(loop(0).back_edge);
            have forall (j: uint64) { j < i implies defined(p[j]) } by {
                intro() { intro() {
                    if j < at(loop(0).head, i) {
                        instantiate(at(loop(0).head, forall (j: uint64) { j < i implies defined(p[j]) }), j);
                        apply(separation::separate_elements(p, at(loop(0).head, i), j));
                        have separate(statement(1).statement(0).footprint, memory(p[j])) by { close(); }
                        have at(statement(1).statement(0).exit, defined(p[j])) by { close(); }
                        have separate(statement(1).statement(1).footprint, memory(p[j])) by { close(); }
                        have defined(p[j]) by { close(); }
                        close();
                    } else {
                        apply(integer::uint64_add_to_integer(at(loop(0).head, i), 1u64));
                        have to_integer(j) <= to_integer(at(loop(0).head, i)) by { close(); }
                        have to_integer(at(loop(0).head, i)) <= to_integer(j) by { close(); }
                        have j == at(loop(0).head, i) by { close(); }
                        rewrite(j, at(loop(0).head, i));
                        close();
                    }
                } }
            }
        }
        otherwise {
            have forall (j: uint64) { j < i implies defined(p[j]) } by { close(); }
            finish();
            have forall (j: uint64) { j <= i implies defined(p[j]) } by { close(); }
            step();
            close();
        }
    }
}
```

```expect
fail: could not establish `forall (j: uint64) { j <= i implies defined(p[j]) }`
```
