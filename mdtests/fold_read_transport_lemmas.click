function zeros(v: int32[], lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(if v[k] == 0 { 1 } else { 0 }) })
}

theorem same_zeros(p: int32[], q: int32[], lo: int32, n: int32, hi: int32) {
    requires 0 <= lo;
    requires 0 <= hi;
    requires hi <= n;
    requires viewable(p[0..n]);
    requires viewable(q[0..n]);
    requires forall (k: int32) { lo <= k and k < n implies p[k] == q[k] };
    ensures zeros(p, lo, hi) == zeros(q, lo, hi) by {
        let ih = induct(hi);
        if hi <= lo {
            have zeros(p, lo, hi) == 0;
            have zeros(q, lo, hi) == 0;
            close();
        } else {
            have lo < hi;
            have 0 <= to_integer(hi - 1) by { close(); }
            have to_integer(hi - 1) < to_integer(hi) by { close(); }
            have to_integer(hi - 1) <= to_integer(n) by { close(); }
            apply(ih(hi - 1));
            have to_integer(hi - 1) < to_integer(n) by { close(); }
            have to_integer(lo) <= to_integer(hi - 1) by { close(); }
            have lo <= (hi - 1) and (hi - 1) < n;
            instantiate(forall (k: int32) { lo <= k and k < n implies p[k] == q[k] }, hi - 1);
            have to_integer(lo) <= to_integer(hi - 1) by { close(); }
            have to_integer(hi - 1) < 2147483647 by { close(); }
            have zeros(p, lo, hi) == zeros(p, lo, hi - 1) + to_integer(if p[(hi - 1)] == 0 { 1 } else { 0 });
            rewrite(zeros(p, lo, hi), zeros(p, lo, hi - 1) + to_integer(if p[(hi - 1)] == 0 { 1 } else { 0 }));
            have zeros(q, lo, hi) == zeros(q, lo, hi - 1) + to_integer(if q[(hi - 1)] == 0 { 1 } else { 0 });
            rewrite(zeros(q, lo, hi), zeros(q, lo, hi - 1) + to_integer(if q[(hi - 1)] == 0 { 1 } else { 0 }));
            rewrite(p[hi - 1], q[hi - 1]);
            close();
        }
    }
}
