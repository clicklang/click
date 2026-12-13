theorem rewrite_quantified_read_in_index(a: int32[], b: int32[], x: int32) {
    requires forall (k: int32) { a[k] == x };
    requires b[x] != 0;
    ensures forall (k: int32) { b[a[k]] != 0 } by {
        intro() {
            instantiate(forall (k: int32) { a[k] == x }, k);
            rewrite(a[k], x);
            close();
        }
    }
}
