bound TotalOrder<K> {
    function lt(a: K, b: K) -> Bool;

    law irreflexive(a: K) {
        ensures not lt(a, a);
    }

    law transitive(a: K, b: K, c: K) {
        requires lt(a, b);
        requires lt(b, c);
        ensures lt(a, c);
    }

    law total(a: K, b: K) {
        ensures lt(a, b) or a == b or lt(b, a);
    }
}

function less(a: int32, b: int32) -> Bool { a < b }

theorem irreflexive(a: int32) {
    ensures not less(a, a) by {
        reveal(less(a, a));
        close();
    }
}

theorem transitive(a: int32, b: int32, c: int32) {
    requires less(a, b);
    requires less(b, c);
    ensures less(a, c) by {
        reveal(less(a, b));
        reveal(less(b, c));
        reveal(less(a, c));
        have a < b;
        have b < c;
        have a < c;
        close();
    }
}

theorem total(a: int32, b: int32) {
    ensures less(a, b) or a == b or less(b, a) by {
        reveal(less(a, b));
        reveal(less(b, a));
        if a < b { close(); } else {
            if a == b { close(); } else {
                have b < a;
                close();
            }
        }
    }
}

instance TotalOrder<int32> {
    function lt = less;
    law irreflexive = irreflexive;
    law transitive = transitive;
    law total = total;
}

// The earlier record may have a different payload even when its key equals p.
theorem prefix<K: TotalOrder>(k: K, p: K, t: K) {
    requires not TotalOrder::lt(p, k);
    requires TotalOrder::lt(p, t);
    ensures TotalOrder::lt(k, t) and k != t by {
        have TotalOrder::lt(k, t) by {
            apply(TotalOrder::total(k, p));
            if k == p {
                rewrite(k, p);
                close();
            } else {
                have TotalOrder::lt(k, p);
                apply(TotalOrder::transitive(k, p, t));
                close();
            }
        }
        apply(TotalOrder::irreflexive(t));
        if k == t {
            rewrite(k, t);
            close();
        } else {
            close();
        }
    }
}
