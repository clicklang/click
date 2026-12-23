verifying "t.c";
contract int32 Spinner(int32 x) diverges { ensures result == 1; }
int32 run(struct ops* ops, int32 x) { views ops->step; requires Spinner(ops->step); ensures result == 1; }
