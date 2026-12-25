# A refusal beside a footprint separation proved in a loop names its reason

`put` writes `a[0]`, so the equality is false. The nested proof holds a
separation from the call's footprint, which it proved itself; `close()` reads
it in the form it was written and reports the refusal as usual.

```c filename=footprint_refusal.c
int put(int *p) { *p = 1; return 1; }
int run(int *a, const int *b, int n) {
    int r = 0;
    int i = 0;
    while (i < n) {
        r = put(a);
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "footprint_refusal.c";
int32 put(int32* p) { owns p[0..1]; ensures result == 1; } by { step(); step(); }
int32 run(int32* a, const int32* b, int32 n) {
    owns a[0..1]; views b[0..n];
    requires 0 < n;
    requires forall (k: int32) { 0 <= k and k < n implies separate(memory(a[0..1]), memory(b[k])) };
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        maintain by {
            step();
            have forall (k: int32) { 0 <= k and k < n implies b[k] == b[k] } by { intro() { intro() {
                instantiate(forall (k: int32) { 0 <= k and k < n implies separate(memory(a[0..1]), memory(b[k])) }, k);
                have separate(statement(2).statement(0).call(put, 0).footprint, memory(b[k])) by { close(); }
                have at(statement(2).statement(0).call(put, 0).effect, a[0]) == at(statement(2).statement(0).call(put, 0).entry, a[0]) by { close(); }
                close();
            } } }
            step();
        }
    }
    step_until(function.exit); close();
}
```

```expect
fail: `a[0]` may have changed since the retained_state the other side reads
```
