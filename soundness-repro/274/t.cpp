struct Restore { int* pointer; int saved; explicit Restore(int* slot) noexcept : pointer(slot), saved(*slot) { *pointer = 9; } ~Restore() noexcept { *pointer = saved; } };
int f(int& value, int n) {
    try { Restore guard(&value); if (n > 5) { throw 7; } }
    catch (int e) { return value; }
    return value;
}
