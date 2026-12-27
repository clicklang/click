# Sorting by payload cannot justify an exclusion by key

```c filename=projection.c
struct Entry {
    int key;
    int payload;
};

int drop(const struct Entry *earlier, const struct Entry *pivot, int target) {
    return pivot->key < target;
}
```

```click
verifying "projection.c";

theorem excludes(k: int32, p: int32, t: int32) {
    requires k <= p;
    requires p < t;
    ensures k != t;
}

// e.g. earlier = {7, 1}, pivot = {3, 2}, target = 7.
int32 drop(const struct Entry* earlier, const struct Entry* pivot, int32 target) {
    views earlier->key;
    views pivot->key;
    views earlier->payload;
    views pivot->payload;
    requires earlier->payload <= pivot->payload;
    ensures result != 0 implies earlier->key != target by {
        step_until(function.exit);
        if result != 0 {
            apply(excludes(earlier->key, pivot->key, target));
            close();
        } else {
            close();
        }
    }
}
```

```expect
fail: earlier->key <= pivot->key
```
