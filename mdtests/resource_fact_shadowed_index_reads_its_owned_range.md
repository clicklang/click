# A nested index with the same name may read its own range

The inner `k` reuses the outer name with its own range, `0..n`, which the body
owns. The outer range `0..1` does not apply to `p[k]`.

```c filename=first.c
int first(int *p) { return p[0]; }
```

```click
resource zeros(p: int32*, n: int32) {
    owns p[0..n];
    fact 0 <= n;
    fact forall (k: int32) {
        0 <= k and k < 1 implies forall (k: int32) {
            0 <= k and k < n implies p[k] == 0
        }
    };
}

verifying "first.c";

int32 first(int32 *p) {
    owns zeros(p, 1);
    ensures result == 0;
} by {
    unfold(zeros(p, 1));
    have forall (k: int32) { 0 <= k and k < 1 implies p[k] == 0 } by {
        instantiate(forall (k: int32) {
            0 <= k and k < 1 implies forall (k: int32) {
                0 <= k and k < 1 implies p[k] == 0
            }
        }, 0);
        close();
    }
    have p[0] == 0 by {
        instantiate(forall (k: int32) { 0 <= k and k < 1 implies p[k] == 0 }, 0);
        close();
    }
    step_until(function.exit);
    fold(zeros(p, 1));
    close();
}
```

```expect
pass
```
