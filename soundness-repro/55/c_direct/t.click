verifying "t.c";
contract int32 Spinner(int32 x) diverges { ensures result == 1; }
int32 run(int32 (*step)(int32), int32 x) { requires Spinner(step); ensures result == 1; }
