import click::rust::vec;
verifying "slots.rs";

fn loans::wrapped<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    requires 0u64 < v.len();
    ensures result == old(v[0u64]);
    ensures v.len() == old(v.len());
    ensures v[0u64] == Option<Box<T>>::None;
}

fn loans::shared<T>(v: &Vec<Option<Box<T>>>) -> bool {
    ensures old(v.len()) == 0u64 implies result == false;
    ensures 0u64 < old(v.len()) implies result == true;
}

fn loans::exclusive<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    ensures old(v.len()) == 0u64 implies result == false;
    ensures 0u64 < old(v.len()) implies result == true;
}

fn loans::exchange<T>(v: &mut Vec<Option<Box<T>>>) {
    ensures v.len() == old(v.len());
} by {
    step_until(statement(1).call(0).entry);
    step();
    match statement(1).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(x) => {
            step_until(statement(1).statement(0).call(0).entry);
            step();
            match statement(1).statement(0).call(0).result {
                Option::None => { step_until(function.exit); },
                Option::Some(y) => {
                    unfold(write_item<Option<Box<T>>>(statement(1).call(0).result));
                    unfold(write_slot<Option<Box<T>>>(x));
                    unfold(write_item<Option<Box<T>>>(statement(1).statement(0).call(0).result));
                    unfold(write_slot<Option<Box<T>>>(y));
                    step_until(statement(1).statement(0).statement(1).call(0).entry);
                    step();
                    fold(write_slot<Option<Box<T>>>(y));
                    fold(write_item<Option<Box<T>>>(statement(1).statement(0).call(0).result));
                    fold(write_slot<Option<Box<T>>>(x));
                    fold(write_item<Option<Box<T>>>(statement(1).call(0).result));
                    step_until(function.exit);
                },
            }
        },
    }
}

fn loans::occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    ensures old(v.len()) == 0u64 implies result == false;
} by {
    step_until(statement(1).call(0).entry);
    step();
    match statement(1).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(x) => {
            unfold(read_contents<Option<Box<T>>>(statement(1).call(0).result));
            unfold(read_slot<Option<Box<T>>>(x));
            match *x {
                Option::None => { step_until(function.exit); },
                Option::Some(b) => { step_until(function.exit); },
            }
        },
    }
}
