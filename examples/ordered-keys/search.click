import "order.click";
verifying "search.c";

contract int32 ByKey(int32 a, int32 b, uint32* calls) {
    owns *calls;
    ensures *calls == (old(*calls) + 1 : uint32);
    ensures result < 0 implies TotalOrder::lt(a, b);
    ensures result == 0 implies a == b;
    ensures result > 0 implies TotalOrder::lt(b, a);
}

int32 compare_keys(int32 a, int32 b, uint32* calls) {
    owns *calls;
    ensures *calls == (old(*calls) + 1 : uint32);
    ensures result < 0 implies TotalOrder::lt(a, b) by {
        reveal(TotalOrder::lt(a, b));
    }
    ensures result == 0 implies a == b;
    ensures result > 0 implies TotalOrder::lt(b, a) by {
        reveal(TotalOrder::lt(b, a));
    }
}

theorem comparison() {
    ensures ByKey(&compare_keys) by {
        reveal(ByKey(&compare_keys));
        close();
    }
}

theorem negative_excludes(k: int32, p: int32, t: int32, code: int32) {
    requires not TotalOrder::lt(p, k);
    requires code < 0 implies TotalOrder::lt(p, t);
    ensures code < 0 implies k != t by {
        if code < 0 {
            apply(code < 0 implies TotalOrder::lt(p, t));
            apply(prefix(k, p, t));
            close();
        } else {
            close();
        }
    }
}

int32 compare_pivot(int32 (*compare)(int32, int32, uint32*),
                    const struct Entry* earlier, const struct Entry* pivot,
                    int32 target, uint32* calls) {
    requires ByKey(compare);
    views earlier->key;
    views pivot->key;
    owns *calls;
    requires not TotalOrder::lt(pivot->key, earlier->key);
    ensures *calls == (old(*calls) + 1 : uint32);
    ensures earlier->key == old(earlier->key);
    ensures pivot->key == old(pivot->key);
    ensures result < 0 implies earlier->key != target by {
        step_until(function.exit);
        apply(negative_excludes(earlier->key, pivot->key, target, result));
        close();
    }
}

int32 counted_search_step(const struct Entry* earlier, const struct Entry* pivot,
                          int32 target, uint32* calls) {
    views earlier->key;
    views pivot->key;
    owns *calls;
    requires not TotalOrder::lt(pivot->key, earlier->key);
    ensures *calls == (old(*calls) + 1 : uint32);
    ensures result < 0 implies earlier->key != target;
} by { apply(comparison()); }
