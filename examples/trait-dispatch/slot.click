import "model.click";
verifying "slot.cpp";

class Slot {
    function held(this) -> int32;
}
extern int Slot::replace(int x) {
    ensures result == old(held(this));
    ensures held(this) == Replace::stored<int32>(x);
}
class Cell : Slot {
    function held(this) -> int32 { this->value }
}
int Cell::replace(int x) {
} by {
    reveal(Replace::stored<int32>(x));
    step_until(function.exit);
}
int dispatch(Slot& slot, int x) {
    ensures result == old(held(slot));
    ensures held(slot) == Replace::stored<int32>(x);
}
int exchange(Cell& cell, int x) {
    owns cell;
    ensures result == old(cell.value);
    ensures cell.value == x;
} by {
    reveal(Replace::stored<int32>(x));
    step_until(function.exit);
}
