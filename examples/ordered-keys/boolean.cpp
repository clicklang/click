bool less_key(int a, int b) noexcept {
    return a < b;
}

bool precedes(bool (*lt)(int, int) noexcept, int pivot, int target) noexcept {
    return lt(pivot, target);
}

bool caller(int pivot, int target) noexcept {
    return precedes(&less_key, pivot, target);
}
