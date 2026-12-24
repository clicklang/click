# Unfolding a guarded resource tells its members' bounds

Entry cannot decide `k != 0`, so it learns nothing of the body. Once a case
split decides it, the unfold tells what the fold showed: `q->data` lies in the
object `q` designates. The next fold owes that again.

```c filename=run.c
struct box { int n; int *data; };
int f(struct box *q, int k) { if (k == 0) return 7; return 7; }
```

```click
resource filled_if(q: struct box*, k: int32) {
    if k != 0 {
        owns *q;
        owns q->data[0..1];
    }
}

verifying "run.c";

int32 f(struct box* q, int32 k) {
    owns filled_if(q, k);
    ensures result == 7;
} by {
    if k == 0 {
        step_until(function.exit);
        close();
    } else {
        unfold(filled_if(q, k));
        fold(filled_if(q, k));
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
