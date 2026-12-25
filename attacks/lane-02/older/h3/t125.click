theorem t(x: Integer) {
    ensures truncating_quotient(x, 0) == 0 by { deduce(); }
}
