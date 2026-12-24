verifying "options.rs";

fn option_boxes::maybe(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0;
}

fn option_boxes::dropped(x: u32, make: bool) -> u32 {
    ensures result == x;
}

fn option_boxes::made(x: u32, make: bool) -> Option<Box<option_boxes::Cell>> {
    ensures make implies result != Option<Box<option_boxes::Cell>>::None;
    ensures make implies (match result { Option::Some(b) => b.value, Option::None => 0u32 }) == x;
    ensures make == false implies result == Option<Box<option_boxes::Cell>>::None;
    produces Option<Box<option_boxes::Cell>>(result);
}

// The call's result is tested and moved out whole: no local holds it.
fn option_boxes::read_made(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0;
} by {
    step_until(statement(0).call(0).entry);
    step();
    match statement(0).call(0).result {
        Option::None => {
            unfold(Option<Box<option_boxes::Cell>>(statement(0).call(0).result));
            step_until(function.exit);
        },
        Option::Some(ptr) => {
            unfold(Option<Box<option_boxes::Cell>>(statement(0).call(0).result));
            unfold(Box<option_boxes::Cell>(ptr));
            step_until(function.exit);
        },
    }
}

fn option_boxes::tried(x: u32, make: bool) -> Option<u32> {
    ensures make implies result == Option<u32>::Some(x);
    ensures make == false implies result == Option<u32>::None;
} by {
    step_until(statement(0).call(0).entry);
    step();
    match statement(0).call(0).result {
        Option::None => {
            unfold(Option<Box<option_boxes::Cell>>(statement(0).call(0).result));
            step_until(function.exit);
        },
        Option::Some(ptr) => {
            unfold(Option<Box<option_boxes::Cell>>(statement(0).call(0).result));
            unfold(Box<option_boxes::Cell>(ptr));
            step_until(function.exit);
        },
    }
}
