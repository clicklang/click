pub fn div(o: Option<u32>, a: usize, b: usize) -> u32 { o.expect(["x", "y"][a / b]) }
