pub struct Cell {
    value: u32,
}

pub fn read(b: &Box<Cell>) -> u32 {
    b.value
}

pub fn bump(b: &mut Box<Cell>) {
    b.value = b.value + 1;
}

pub fn owner(x: u32) -> u32 {
    let mut b = Box::new(Cell { value: x });
    bump(&mut b);
    read(&b)
}
