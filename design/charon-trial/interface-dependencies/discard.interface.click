fn slots::discard<U>(x: U) {
    consumes U(x);
    requires Destruct::ready<U>(x);
}
