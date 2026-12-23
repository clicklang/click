import click::integer;
theorem a(hi: int32) { ensures (0..hi).fold(0, |acc, k| { acc + 1 }) == to_integer(hi) by { close(); } }
