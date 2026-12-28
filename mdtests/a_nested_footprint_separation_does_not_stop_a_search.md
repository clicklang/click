# A nested footprint separation does not stop a search

The nested proof first shows the call's footprint separate from `b[k]`. That
fact is written only inside this proof. The search for the next equality reads
every footprint separation in scope and must find its written form there. The
equality is about `a[0]`, which the call writes, so the search ends with an
ordinary refusal.

```c filename=loop.c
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
verifying "loop.c";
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
fail: `a[0]` may have changed
```
