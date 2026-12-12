# A named introduction can shadow a value

The introduced value is `n`. The earlier parameter is `outer.n`,
and free occurrences of the parameter in the goal keep their meaning.

```click
theorem explicit_shadow(n: int32) {
    requires n == 7;
    ensures forall (k: int32) { n == 7 and k == k } by {
        intro(n) {
            have outer.n == 7 by close();
            have n == n by close();
            close();
        }
    }
}

theorem nested_shadow(n: int32) {
    requires n == 7;
    ensures forall (a: int32) { forall (b: int32) { n == 7 and a == a and b == b } } by {
        intro(n) {
            intro(n) {
                have outer.outer.n == 7 by close();
                have outer.n == outer.n by close();
                close();
            }
        }
    }
}

theorem nested_inherited_shadow(n: int32) {
    requires n == 7;
    ensures forall (a: int32) { forall (n: int32) { a == a and n == n } } by {
        intro(n) {
            intro() {
                have outer.outer.n == 7 by close();
                have n == n by close();
                close();
            }
        }
    }
}

theorem integer_shadow(n: Integer) {
    requires n == 7;
    ensures forall (k: Integer) { n == 7 and k == k } by {
        intro(n) {
            have outer.n == 7 by close();
            close();
        }
    }
}

spec enum Outcome { Zero, One }

theorem algebraic_shadow(n: Outcome) {
    requires n == Outcome::Zero;
    ensures forall (k: Outcome) { n == Outcome::Zero and k == k } by {
        intro(n) {
            have outer.n == Outcome::Zero by close();
            close();
        }
    }
}

theorem mixed_shadow(n: Integer) {
    requires n == 7;
    ensures forall (k: int32) { n == 7 and k == k } by {
        intro(n) {
            have outer.n == 7 by close();
            close();
        }
    }
}
```

```expect
pass
```
