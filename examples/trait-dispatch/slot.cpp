struct Slot {
    virtual int replace(int x) noexcept = 0;
};
struct Cell : Slot {
    int value;
    int replace(int x) noexcept override {
        int previous = value;
        value = x;
        return previous;
    }
};
int dispatch(Slot& slot, int x) noexcept {
    return slot.replace(x);
}
int exchange(Cell& cell, int x) noexcept {
    return dispatch(cell, x);
}
