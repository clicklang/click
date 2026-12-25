theorem t(x: Integer) {
    ensures 0 * truncating_quotient(x, 0) + truncating_remainder(x, 0) == x by { close(); }
}
