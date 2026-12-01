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

pub fn clear(o: &mut Option<Box<Cell>>) {
    *o = None;
}

pub fn set(o: &mut Option<Box<Cell>>, x: u32) {
    *o = Some(Box::new(Cell { value: x }));
}

pub fn cleared(x: u32) -> u32 {
    let mut o = Some(Box::new(Cell { value: x }));
    clear(&mut o);
    x
}
