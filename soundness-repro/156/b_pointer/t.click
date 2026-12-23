verifying "t.c";
function head(s: uint8*) -> uint8 { s[0] }
void w(uint8* p) { owns p[0..1]; requires head(p) == 7u8; ensures 0 == 1; }
by { step_until(function.exit);
  have head(p) == 1u8 by { reveal(head(p)); close(); }
  have head(p) == 7u8 by { close(); }
  close(); }
