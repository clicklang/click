verifying "options.rs";

fn option_boxes::maybe(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0;
}

fn option_boxes::dropped(x: u32, make: bool) -> u32 {
    ensures result == x;
}

fn option_boxes::made(x: u32, make: bool) -> Option<Box<option_boxes::Cell>> {
    ensures make implies result != 0;
    ensures make implies result.value == x;
    ensures make == false implies result == 0;
    produces Option<Box<option_boxes::Cell>>(result);
}

// The call's result is tested and moved out whole: no local holds it.
fn option_boxes::read_made(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0;
}

fn option_boxes::tried(x: u32, make: bool) -> Option<u32> {
    ensures make implies result == Option<u32>::Some(x);
    ensures make == false implies result == Option<u32>::None;
}
