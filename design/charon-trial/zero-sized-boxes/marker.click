verifying "marker.rs";

// A box of a zero-sized type, `Box<Marker>`, allocates nothing: `Box::new`
// returns a non-null, aligned pointer that owns no allocation, and its drop
// frees none. `*b` is the empty range.

fn zero_sized_boxes::make() -> Box<zero_sized_boxes::Marker> {
    produces Box<zero_sized_boxes::Marker>(result);
    ensures result != 0;
}

fn zero_sized_boxes::discard(b: Box<zero_sized_boxes::Marker>) {
    consumes Box<zero_sized_boxes::Marker>(b);
}

fn zero_sized_boxes::round() {
    ensures true;
}
