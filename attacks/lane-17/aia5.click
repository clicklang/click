verifying "aia5.c";
resource opt(p: int32*) { if p != 0 { owns allocation(p, 4); owns p[0..1]; } }
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource cellonly(p: int32*) { owns p[0..1]; }
int32* mk() { produces opt(result); }
