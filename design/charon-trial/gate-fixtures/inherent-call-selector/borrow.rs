pub struct Acc {
    pub a: u16,
}
impl Acc {
    fn set(&mut self) {
        self.a = 1;
    }
    pub fn run(&mut self) {
        self.set();
    }
}
fn put(x: &mut u16) {
    *x = 1;
}
pub fn free_run(x: &mut u16) {
    put(x);
}
