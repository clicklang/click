bound Replace<T> {
    function stored(x: T) -> T;
}

function keep(x: int32) -> int32 { x }
function clear(x: uint32) -> uint32 { 0u32 }

instance Replace<int32> { function stored = keep; }
instance Replace<uint32> { function stored = clear; }
