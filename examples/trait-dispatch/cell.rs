pub trait Slot {
    fn replace(&mut self, x: i32) -> i32;
}

pub struct Cell {
    pub value: i32,
}

impl Slot for Cell {
    fn replace(&mut self, x: i32) -> i32 {
        let previous = self.value;
        self.value = x;
        previous
    }
}

pub fn dispatch(slot: &mut dyn Slot, x: i32) -> i32 {
    slot.replace(x)
}

pub fn exchange(cell: &mut Cell, x: i32) -> i32 {
    dispatch(cell, x)
}
