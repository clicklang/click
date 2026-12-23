verifying "t.c";
contract int32 Spinner(int32 x) diverges { ensures result == 1; }
contract int32 Calm(int32 x) { ensures result == 1; }
theorem calm(callback: int32 (*)(int32)) executes callback(int32 x) {
    requires Spinner(callback);
    ensures Calm(callback) by { step(Spinner); close(); }
}
int32 run(int32 (*step)(int32), int32 x) { requires Calm(step); ensures result == 1; }
int32 outer(int32 (*step)(int32), int32 x) { requires Spinner(step); ensures result == 1; } by { apply(calm(step)); }
