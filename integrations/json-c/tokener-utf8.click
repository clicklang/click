verifying "json_tokener.c";

int32 json_tokener_validate_utf8(char c, uint32 *nBytes) {
    requires nBytes != 0;
    owns *nBytes;
    let b = c as uint8;
    ensures old(*nBytes) == 0u32 and b < 128u8 implies result == 1 and *nBytes == 0u32;
    ensures old(*nBytes) == 0u32 and b >= 128u8 and (b & 224u8) == 192u8 implies result == 1 and *nBytes == 1u32;
    ensures old(*nBytes) == 0u32 and b >= 128u8 and (b & 224u8) != 192u8 and (b & 240u8) == 224u8 implies result == 1 and *nBytes == 2u32;
    ensures old(*nBytes) == 0u32 and b >= 128u8 and (b & 224u8) != 192u8 and (b & 240u8) != 224u8 and (b & 248u8) == 240u8 implies result == 1 and *nBytes == 3u32;
    ensures old(*nBytes) == 0u32 and b >= 128u8 and (b & 224u8) != 192u8 and (b & 240u8) != 224u8 and (b & 248u8) != 240u8 implies result == 0 and *nBytes == 0u32;
    ensures old(*nBytes) != 0u32 and (b & 192u8) == 128u8 implies result == 1 and *nBytes == old(*nBytes) - 1u32;
    ensures old(*nBytes) != 0u32 and (b & 192u8) != 128u8 implies result == 0 and *nBytes == old(*nBytes);
}
