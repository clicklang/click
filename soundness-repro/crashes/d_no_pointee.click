theorem t(p: int32*, q: int32*) { requires same_allocation(p, q); ensures (q as (uint8 *)) - (p as (uint8 *)) == 0i64 by { close(); } }
