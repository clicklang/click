import click::rust::vec;
verifying "records.rs";

impl Drop for owned_drop::Drain {
    fn drop(&mut self) {
        owns *self;
        consumes Option<Box<u32>>(self.slot);
        ensures self.slot == Option<Box<u32>>::None;
    } by {
        match self.slot {
            Option::None => {
                unfold(Option<Box<u32>>(self.slot));
                step_until(function.exit);
            },
            Option::Some(b) => {
                unfold(Option<Box<u32>>(self.slot));
                unfold(Box<u32>(b));
                step_until(function.exit);
            },
        }
    }
}

// Reusing the entry value here would drop Some(b) twice.
impl Destruct for owned_drop::Drain {
    fn drop_glue(self) {} by {
        step_until(call(owned_drop::Drain::drop, 0).entry);
        step();
        have self.slot == Option<Box<u32>>::None;
        step_until(function.exit);
    }
}

// Even when the value owns no resources, the guard still matters.
impl Drop for owned_drop::Ticket {
    fn drop(&mut self) {
        owns *self;
        requires self.state == 0u32;
    }
}

impl Destruct for owned_drop::Ticket {
    fn drop_glue(self) {
        requires self.state == 0u32;
    }
}

impl<U> Drop for owned_drop::Batch<U> {
    fn drop(&mut self) {
        owns *self;
        requires self.state == 0u32;
        ensures self.contents == old(self.contents);
    }
}

impl<T> Destruct for owned_drop::Batch<T> {
    fn drop_glue(self) {
        requires self.state == 0u32;
        requires Destruct::ready<Vec<T>>(self.contents);
    } by {
        step_until(call(owned_drop::Batch<T>::drop, 0).entry);
        step();
        step_until(function.exit);
    }
}

fn owned_drop::pass<T>(x: T) -> T {
    ensures result == x;
}

fn owned_drop::swap<T>(left: &mut T, right: &mut T) {
    owns *left;
    owns *right;
    consumes T(*left);
    consumes T(*right);
    produces T(*left);
    produces T(*right);
    ensures *left == old(*right);
    ensures *right == old(*left);
}

fn owned_drop::discard<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
}

fn owned_drop::finish(d: owned_drop::Drain, rows: Vec<Option<owned_drop::Drain>>) {
    consumes owned_drop::Drain(d);
    consumes Vec<Option<owned_drop::Drain>>(rows);
}

fn owned_drop::run(work: owned_drop::Work) {
    consumes owned_drop::Work(work);
}

fn owned_drop::release(state: u32, other: u32) {
    requires state == 0u32;
    requires other == 0u32;
    ensures true;
}

fn owned_drop::optional_ticket(slot: Option<owned_drop::Ticket>) {
    requires match slot {
        Option::None => true,
        Option::Some(ticket) => Destruct::ready<owned_drop::Ticket>(ticket),
    };
    ensures true;
}

fn owned_drop::relay(d: owned_drop::Batch<Box<u32>>) -> owned_drop::Batch<Box<u32>> {
    ensures result == old(d);
}

fn owned_drop::exchange<A>(
    a: &mut Vec<Option<owned_drop::Batch<A>>>,
    b: &mut Vec<Option<owned_drop::Batch<A>>>,
) {
    ensures *a == old(*b);
    ensures *b == old(*a);
}

fn owned_drop::close(batch: owned_drop::Batch<Box<u32>>) {
    requires batch.state == 0u32;
    consumes owned_drop::Batch<Box<u32>>(batch);
}

fn owned_drop::clear<U>(rows: Vec<Option<owned_drop::Batch<U>>>) {
    requires Destruct::ready<Vec<Option<owned_drop::Batch<U>>>>(rows);
    consumes Vec<Option<owned_drop::Batch<U>>>(rows);
}

fn owned_drop::build(slot: Option<Box<u32>>) {
    consumes Option<Box<u32>>(slot);
} by {
    step_until(statement(1).call(0).entry);
    fold(Option<owned_drop::Drain>(statement(1).region(5).result));
    step_until(function.exit);
}

// A box already supplies the address at which to read the guard.
fn owned_drop::boxed_ticket(ticket: Box<owned_drop::Ticket>) {
    requires ticket.state == 0u32;
    consumes Box<owned_drop::Ticket>(ticket);
}

fn owned_drop::ticket_slots(tickets: Vec<Option<Box<owned_drop::Ticket>>>) {
    requires Destruct::ready<Vec<Option<Box<owned_drop::Ticket>>>>(tickets);
    consumes Vec<Option<Box<owned_drop::Ticket>>>(tickets);
}

// The same guard applies to an inline element and a pointed-to record.
fn owned_drop::batches<T>(rows: Vec<owned_drop::Batch<T>>) {
    requires forall (i: usize) {
        i < click::rust::vec::len(rows) implies
            Destruct::ready<owned_drop::Batch<T>>(click::rust::vec::get(rows, i))
    };
    consumes Vec<owned_drop::Batch<T>>(rows);
}

fn owned_drop::boxed_batches<T>(rows: Vec<Box<owned_drop::Batch<T>>>) {
    requires Destruct::ready<Vec<Box<owned_drop::Batch<T>>>>(rows);
    consumes Vec<Box<owned_drop::Batch<T>>>(rows);
}

fn owned_drop::nested_boxes<T>(items: Vec<Box<Box<T>>>) {
    requires Destruct::ready<Vec<Box<Box<T>>>>(items);
    consumes Vec<Box<Box<T>>>(items);
}

// Only the unselected vector is destroyed. The caller keeps the other owner.
fn owned_drop::choose(
    a: Vec<Option<owned_drop::Drain>>,
    b: Vec<Option<owned_drop::Drain>>,
    second: bool,
) -> Vec<Option<owned_drop::Drain>> {
    ensures result == (if second { b } else { a });
}
