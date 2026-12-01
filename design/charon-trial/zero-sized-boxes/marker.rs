pub struct Marker;

pub fn make() -> Box<Marker> {
    let marker = Marker;
    Box::new(marker)
}

pub fn discard(b: Box<Marker>) {
    let _kept = b;
}

pub fn round() {
    let marker = Marker;
    let _b = Box::new(marker);
}
