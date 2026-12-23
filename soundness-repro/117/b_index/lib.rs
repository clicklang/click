pub fn pick(o: Option<u32>, a: usize) -> u32 { o.expect(["x", "y"][a]) }
