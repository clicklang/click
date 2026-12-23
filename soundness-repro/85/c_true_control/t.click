function total(n: int32, f: fn(int32) -> int32) -> int32 { (0..n).fold(0, |acc: int32, k: int32| -> int32 { acc ^ f(k) }) }
theorem values() {
  ensures total(2, |x: int32| -> int32 { total(3, |y: int32| -> int32 { x }) }) == 1 by { close(); }
  ensures total(2, |x: int32| -> int32 { total(3, |y: int32| -> int32 { y }) }) == 0 by { close(); }
}
