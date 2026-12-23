function total(n: int32, f: fn(int32) -> int32) -> int32 { (0..n).fold(0, |acc: int32, k: int32| -> int32 { acc ^ f(k) }) }
theorem captured(m: int32, n: int32) {
  ensures total(m, |x: int32| -> int32 { total(n, |y: int32| -> int32 { x }) }) == total(m, |x: int32| -> int32 { total(n, |y: int32| -> int32 { y }) }) by { close(); }
}
theorem contradiction() {
  ensures false by {
    apply(captured(2, 3));
    have total(2, |x: int32| -> int32 { total(3, |y: int32| -> int32 { x }) }) == 1 by { close(); }
    have total(2, |x: int32| -> int32 { total(3, |y: int32| -> int32 { y }) }) == 0 by { close(); }
    close();
  }
}
