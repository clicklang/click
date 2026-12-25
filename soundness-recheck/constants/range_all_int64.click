theorem wrong(n: int64) {
    requires n == 3000000002i64;
    ensures (3000000000i64..n).all(|k| { k == 5i64 });
}
