verifying "owned.rs";
import click::separation;

// A value of an unbounded type parameter owns what its type owns, `T(x)`:
// `boxed` moves `x` in, consuming `T(x)` from its caller, and the box it
// returns owns it, `Box<T>(result)` holding `T(*result)`. At `u32`, which
// owns nothing, `T(x)` is not written.

fn owned_generics::boxed<T>(x: T) -> Box<T> {
    produces Box<T>(result);
    ensures result != 0;
    ensures *result == x;
}

fn owned_generics::boxed_word(x: u32) -> u32 {
    ensures result == x;
}

// `unboxed` moves the value out of a box it is given: it consumes the
// caller's `Box<T>(b)`, which owns `*b` and `T(*b)`, frees the box, and
// returns `*b` with what it owns. `unboxed_word` gets back the word it boxed.

fn owned_generics::unboxed<T>(b: Box<T>) -> T {
    consumes Box<T>(b);
    ensures result == old(*b);
}

fn owned_generics::unboxed_word(x: u32) -> u32 {
    ensures result == x;
}

// `unwrap_nested` moves the inner box out of the outer one and frees the
// outer one. A box's value is its address and the value in it, so
// `result == old(*b)` says the inner box comes out with its `u32`:
// `**b` read at entry. The freed 8 bytes and the outer allocation token are
// separate from the inner box, so the drop's footprint is too; restricted to
// the inner box's cell, that footprint leaves `**b` unchanged.

fn owned_generics::unwrap_nested(b: Box<Box<u32>>) -> Box<u32> {
    consumes Box<Box<u32>>(b);
    produces Box<u32>(result);
    ensures result == old(*b);
} by {
    step_until(call(Box::drop<Box<u32>>, 0).entry);
    have separate(memory((b as (uint8*))[0..8]), Box<u32>(old(*b)));
    unfold(Box<Box<u32>>(b));
    have separate(allocation(b, 8), Box<u32>(old(*b)));
    // Unfolding the inner box publishes the cell it contains.
    unfold(Box<u32>(old(*b)));
    fold(Box<u32>(old(*b)));
    step();
    have separate(call(Box::drop<Box<u32>>, 0).footprint, Box<u32>(old(*b))) by {
        deduce(
            separate(memory((b as (uint8*))[0..8]), Box<u32>(old(*b))),
            separate(allocation(b, 8), Box<u32>(old(*b)))
        );
    }
    have contains(call(Box::drop<Box<u32>>, 0).footprint, call(Box::drop<Box<u32>>, 0).footprint) by {
        apply(separation::contains_refl(call(Box::drop<Box<u32>>, 0).footprint));
    }
    have contains(Box<u32>(old(*b)), memory(old(*b)[0]));
    have separate(call(Box::drop<Box<u32>>, 0).footprint, memory(old(*b)[0])) by {
        apply(separation::separate_restrict(
            call(Box::drop<Box<u32>>, 0).footprint,
            Box<u32>(old(*b)),
            call(Box::drop<Box<u32>>, 0).footprint,
            memory(old(*b)[0])
        ));
    }
    have at(call(Box::drop<Box<u32>>, 0).exit, statement(0).result[0])
        == at(call(Box::drop<Box<u32>>, 0).entry, statement(0).result[0]) by {
        preserve(memory(old(*b)[0]), call(Box::drop<Box<u32>>, 0));
    }
    step_until(function.exit);
}

// `wrap` boxes a box by the generic `boxed`. At `T = Box<u32>`, `boxed`'s
// `*result == x` compares box values, so the inner box keeps the `u32` it
// held: `**result == old(*b)`.

fn owned_generics::wrap(b: Box<u32>) -> Box<Box<u32>> {
    consumes Box<u32>(b);
    produces Box<Box<u32>>(result);
    ensures *result == b;
}
