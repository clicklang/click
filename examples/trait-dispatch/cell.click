import "model.click";
verifying "cell.rs";

trait slots::Slot {
    function held(self) -> i32;
    fn replace(&mut self, x: i32) -> i32 {
        ensures result == old(held(self));
        ensures held(self) == Replace::stored<int32>(x);
    }
}

impl slots::Slot for slots::Cell {
    function held(self) -> i32 { self.value }
    fn replace(&mut self, x: i32) -> i32 {
    } by {
        reveal(Replace::stored<int32>(x));
        step_until(function.exit);
    }
}

fn slots::dispatch(slot: &mut dyn slots::Slot, x: i32) -> i32 {
    ensures result == old(held(slot));
    ensures held(slot) == Replace::stored<int32>(x);
}

fn slots::exchange(cell: &mut slots::Cell, x: i32) -> i32 {
    ensures result == old(cell.value);
    ensures cell.value == x;
} by {
    reveal(Replace::stored<int32>(x));
    step_until(statement(0).call(0).argument(0).binding.entry);
    let { object_resource(): packed } = step(statement(0).call(0).argument(0).binding);
    step_until(function.exit);
}
