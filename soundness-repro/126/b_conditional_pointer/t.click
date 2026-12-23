theorem all(p: int32*, q: int32*) {
    requires exists (i: int32) { (if i == 0 { p } else { q }) == q };
    ensures forall (i: int32) { (if i == 0 { p } else { q }) == q } by {
        let w = obtain(exists (i: int32) { (if i == 0 { p } else { q }) == q });
        intro() { close(); }
    }
}
