verifying "visible_null_2_to_1.c";
resource pb(p: int32*) { if p != 0 { owns allocation(p, 4); owns p[0..1]; } }
void lose(int32* p) { requires p == 0; consumes 2 of pb(p); produces pb(p); }
