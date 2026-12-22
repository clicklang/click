// A client of the unchanged pcg-c-basic library in ../pcg-basic. It seeds the
// global generator with pcg32_srandom(42, 54), checks the first two outputs
// against the published reference values 0xa15c02b7 and 0x7b47f409, then
// reseeds and checks that the sequence restarts.

verifying "client.c";
verifying "../pcg-basic/pcg_basic.c" as pcg;

import "../pcg-basic/pcg_basic.click";

int32 first_outputs_repeat() {
    owns pcg::pcg32_global;
    ensures result == 1;
} by {
    // Each draw applies XSH-RR to the state at the start of its call.
    step() { requires aligned(&pcg::pcg32_global.state, 8) by close(); }
    step_until(region(2).entry);
    have pcg::pcg32_global.state == 1753877967969059832u64 by close();
    have pcg::pcg32_global.inc == 109u64 by close();

    step() { requires aligned(&pcg::pcg32_global.state, 8) by close(); }
    step_until(region(5).entry);
    have first == 2707161783u32 by close();
    have pcg::pcg32_global.state == 3118741472915405573u64 by close();

    step() { requires aligned(&pcg::pcg32_global.state, 8) by close(); }
    step();
    have second == 2068313097u32 by close();

    step() { requires aligned(&pcg::pcg32_global.state, 8) by close(); }
    step_until(region(9).entry);
    have pcg::pcg32_global.state == 1753877967969059832u64 by close();

    step() { requires aligned(&pcg::pcg32_global.state, 8) by close(); }
    step_until(region(11).entry);
    have again == first by close();
}
