# A loop's false-guard arm can establish facts with ordinary tactics

The guard and invariant prove the theorem's requirement. The application
and the two logical splits establish facts that the loop passes to its
continuation.

```c filename=loop_otherwise_steps.c
void count_down(int n, int route) {
    while (n > 0)
        n--;
}

void count_down_model(int *p, int n) {
    while (n > 0)
        n--;
}
```

```click
verifying "loop_otherwise_steps.c";

function applied(k: int32) -> int32 { k }
function selected(k: int32) -> int32 { k }
function common(k: int32) -> int32 { k }

theorem zero_application(k: int32) {
    requires k == 0;
    ensures applied(k) == k by { reveal(applied(k)); close(); }
}

void count_down(int32 n, int32 route) {
    requires n >= 0;
    requires route == 0 or route == 1;
    requires forall (k: int32) { selected(k) == k };
    requires forall (k: int32) { common(k) == k };
    ensures true;
} by {
    loop ensuring {
        fact applied(n) == n;
        fact selected(n) == n;
        fact common(n) == n;
    } {
        invariant n >= 0;
        decreases n;
        otherwise {
            apply(zero_application(n));
            instantiate(forall (k: int32) { selected(k) == k }, n);
            if route == 0 {
                have common(n) == n by {
                    instantiate(forall (k: int32) { common(k) == k }, n);
                    close();
                }
            } else {
                have common(n) == n by {
                    instantiate(forall (k: int32) { common(k) == k }, n);
                    close();
                }
            }
            cases {
                route == 0 => { have selected(n) == n; }
                route == 1 => { have selected(n) == n; }
            }
        }
    }
    have applied(n) == n by { close(); }
    have selected(n) == n by { close(); }
    have common(n) == n by { close(); }
}

spec enum Model { Empty, Item(int32) }

resource cell(p: int32*) {
    field model: Model;
    owns p[0..1];
}

void count_down_model(int32* p, int32 n) {
    owns c: cell(p);
    requires n >= 0;
    requires forall (k: int32) { common(k) == k };
    ensures true;
} by {
    loop ensuring { fact common(n) == n; } {
        invariant n >= 0;
        decreases n;
        otherwise {
            match old(c.model) {
                Model::Empty => {
                    instantiate(forall (k: int32) { common(k) == k }, n);
                }
                Model::Item(value) => {
                    have value == value;
                    instantiate(forall (k: int32) { common(k) == k }, n);
                }
            }
        }
    }
    have common(n) == n by { close(); }
}
```

```expect
pass
```
