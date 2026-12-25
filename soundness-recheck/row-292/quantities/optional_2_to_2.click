verifying "optional_2_to_2.c";
resource o0(q: int32*) { if q != 0 { owns allocation(q, 4); owns q[0..1]; } }
resource opt(k: int32) { let q: int32* where 0 == 0; owns o0(q); }
void lose() { owns 2 of opt(0);  }
