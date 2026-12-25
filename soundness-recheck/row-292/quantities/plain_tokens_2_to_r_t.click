verifying "plain_tokens_2_to_r_t.c";
abstract resource t(k: int32);
resource r(k: int32) { owns t(k); }
void lose() { consumes 2 of r(0); produces r(0); produces t(0); } by { unfold(r(0)); step_until(function.exit); close(); }
