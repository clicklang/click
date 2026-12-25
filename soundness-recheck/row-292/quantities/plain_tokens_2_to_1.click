verifying "plain_tokens_2_to_1.c";
abstract resource t(k: int32);
resource r(k: int32) { owns t(k); }
void lose() { consumes 2 of r(0); produces r(0); }
