verifying "visible_2_to_1_vacuous.c";
resource pb(p: int32*) { if p != 0 { owns allocation(p, 4); owns p[0..1]; } }
void lose(int32* p) { consumes 2 of pb(p); produces pb(p); }
