theorem t(x: Integer) {
    ensures truncating_remainder(x, 4) >= 0 by { deduce(); }
}
