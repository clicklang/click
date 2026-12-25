import click::int_range;
import click::integer;

// A signed literal in every native format has its mathematical reading.
theorem signed_byte<T: intn>(n: Integer) {
    requires -128 <= n;
    requires n <= 127;
    ensures IntRange::value(IntRange::clamp<T>(n)) == n by {
        apply(intn::width<T>());
        apply(int_range::half_range_minimum(intn::bits<T>()));
        apply(intn::endpoints<T>());
        apply(integer::negate_order(128, int_range::half_range(intn::bits<T>())));
        have -int_range::half_range(intn::bits<T>()) <= -128;
        have IntRange::lo<T>() <= n;
        have 127 <= IntRange::hi<T>();
        have n <= IntRange::hi<T>();
        apply(IntRange::read<T>(n));
        apply(int_range::clip_inside(n, IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}
