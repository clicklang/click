import "math.interface.click";
verifying "app/src/lib.rs";

fn app::value() -> u32 {
    ensures result == 42;
}
