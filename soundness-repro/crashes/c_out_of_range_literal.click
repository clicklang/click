import click::integer;
theorem r(b: int32) { ensures (if b > 0 { to_uint8(300) } else { to_uint8(44) }) == 0u8 by { close(); } }
