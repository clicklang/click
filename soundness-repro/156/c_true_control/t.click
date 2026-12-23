import click::rust::slice;
verifying "t.c";
function head(s: Slice<uint8>) -> uint8 { slice::as_ptr(s)[0] }
void w(uint8* p) { owns p[0..1]; ensures head(slice::from_raw_parts(p, 1u64)) == 1u8; }
by { step_until(function.exit);
  have head(slice::from_raw_parts(p, 1u64)) == 1u8 by { reveal(head(slice::from_raw_parts(p, 1u64))); close(); }
  close(); }
