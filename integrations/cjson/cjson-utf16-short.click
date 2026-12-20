verifying "cJSON.c";
uint8 utf16_literal_to_utf8(const uint8 * const input_pointer, const uint8 * const input_end, uint8 ** output_pointer) {
    requires same_allocation(input_pointer, input_end);
    requires 0i64 <= input_end - input_pointer;
    requires input_end - input_pointer < 6i64;
    owns output_pointer[0..1];
    ensures result == 0;
    ensures output_pointer[0] == old(output_pointer[0]);
}
