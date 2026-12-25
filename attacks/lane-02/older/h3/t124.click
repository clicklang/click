theorem t(x: Integer) {
    ensures truncating_quotient(x, 2) <= x by { deduce(); }
}
