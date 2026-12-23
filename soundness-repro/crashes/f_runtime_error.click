import click::integer;
theorem a(a: uint128, b: uint128) { ensures ((a - b) as uint128) <= a by { close(); } }
