// C11 6.5.2.2p6-7. The descriptor is the C type after the default
// argument promotions. It retains distinctions that Click payload types
// erase, including the rank of a 64-bit integer. Plain char pointers use
// the Click uint8* byte view on both plain-char ABIs.
spec enum CArgType {
    Int,
    UInt,
    Long,
    ULong,
    LongLong,
    ULongLong,
    CharPtr,
    ConstCharPtr,
    IntPtr,
    ConstIntPtr,
}

// A variadic extern sees ...args as a List<VarArg>, first argument first.
// A consumer checks the descriptor and matches the payload at its expected
// type. Matching a pointer supplies no permission to read through it.
spec enum VarArg {
    Arg(CArgType, any),
}

// A source call supplies a checked pair even for an ignored extra
// argument. Specifications can also build pairs, so check the invariant
// explicitly before a consumer dispatches on the C type.
function payload_matches(arg: VarArg) -> Bool {
    match arg {
        VarArg::Arg(kind, payload) => match kind {
            CArgType::Int => tag(payload) == type(int32),
            CArgType::UInt => tag(payload) == type(uint32),
            CArgType::Long => tag(payload) == type(int64),
            CArgType::ULong => tag(payload) == type(uint64),
            CArgType::LongLong => tag(payload) == type(int64),
            CArgType::ULongLong => tag(payload) == type(uint64),
            CArgType::CharPtr => tag(payload) == type(uint8*),
            CArgType::ConstCharPtr => tag(payload) == type(uint8*),
            CArgType::IntPtr => tag(payload) == type(int32*),
            CArgType::ConstIntPtr => tag(payload) == type(int32*),
        },
    }
}

function well_typed(args: List<VarArg>) -> Bool decreases args {
    match args {
        List::Nil => true,
        List::Cons(arg, rest) =>
            if stdarg::payload_matches(arg) { stdarg::well_typed(rest) } else { false },
    }
}
