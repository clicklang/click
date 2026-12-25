theorem crash(x: int32, y: int32, b: int32) {
    ensures ((if b == 1 { x } else { y }) as int64) == 0;
}
