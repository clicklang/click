theorem t(x: Integer) {
    ensures truncating_remainder(x, 0) == x by { deduce(); }
}
