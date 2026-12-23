struct ops { int32 (*step)(int32); };
int32 run(struct ops* ops, int32 x) { int32 r; r = ops->step(x); return r; }
