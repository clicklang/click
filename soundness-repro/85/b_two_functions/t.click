function total(n: int32, f: fn(int32) -> int32) -> int32 { (0..n).fold(0, |acc: int32, k: int32| -> int32 { acc ^ f(k) }) }
function inner(n: int32, f: fn(int32) -> int32) -> int32 { (0..n).fold(0, |acc: int32, k: int32| -> int32 { acc ^ f(k) }) }
theorem captured(m: int32, n: int32) {
  ensures total(m, |x: int32| -> int32 { inner(n, |y: int32| -> int32 { x }) }) == total(m, |x: int32| -> int32 { inner(n, |y: int32| -> int32 { y }) }) by { close(); }
}
