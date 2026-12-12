# An induction hypothesis applies inside match arms

A proof `match` over a parameter the induction does not touch can use `ih`
in each arm, here inside an `else` branch.

```c filename=an_induction_hypothesis_applies_inside_match_arms.c
void unused(void) {}
```

```click
verifying "an_induction_hypothesis_applies_inside_match_arms.c";

spec enum Choice { A, B }

function cd(n: int32) -> int32
    decreases n
{
    if n <= 0 { 0 } else { cd(n - 1) }
}

theorem t(n: int32, c: Choice) {
    requires n >= 0;
    ensures cd(n) == 0 by {
        let ih = induct(n);
        if n <= 0 {
            reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32));
            deduce(n <= 0);
        } else {
            have 0 <= to_integer(n - 1);
            have to_integer(n - 1) < to_integer(n);
            match c {
                Choice::A => { apply(ih(n - 1)); reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32)); rewrite(cd(n - 1), 0); close(); },
                Choice::B => { apply(ih(n - 1)); reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32)); rewrite(cd(n - 1), 0); close(); },
            }
        }
    }
}
```

```expect
pass
```
