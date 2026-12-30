verifying "json_object.c";
import click::bytes;

predicate simple_escape_byte(b: uint8) {
    b == 8u8 or b == 10u8 or b == 13u8 or b == 9u8 or b == 12u8 or b == 34u8 or b == 92u8 or b == 47u8
}

extern int32 printbuf_memappend(struct printbuf *p, const char *buf, int32 size) {
    requires p != 0;
    requires buf != 0;
    views p->buf;
    owns p->bpos;
    views p->size;
    requires 0 <= p->bpos;
    requires 0 <= size;
    requires to_integer(p->bpos) + to_integer(size) + 1 < to_integer(p->size);
    views buf[0u64..(size as uint64)];
    owns p->buf[0u64..(p->size as uint64)];
    ensures result == size;
    ensures p->bpos == old(p->bpos) + size;
    ensures p->buf[p->bpos as uint64] == '\0';
    ensures p->buf == old(p->buf);
    ensures p->size == old(p->size);
    ensures bytes::equal(p->buf, 0u64, old(p->buf), 0u64, old(p->bpos as uint64));
    ensures 0 < size implies p->buf[old(p->bpos as uint64)] == old(buf[0]);
    ensures 1 < size implies p->buf[old(p->bpos as uint64) + 1u64] == old(buf[1]);
}

int32 json_escape_str(struct printbuf *pb, const char *str, uint64 len, int32 flags) {
    requires pb != 0;
    requires str != 0;
    requires len == 1u64;
    views pb->buf;
    owns pb->bpos;
    views pb->size;
    requires 0 <= pb->bpos;
    requires to_integer(pb->bpos) + 3 < to_integer(pb->size);
    views str[0u64..1u64];
    requires simple_escape_byte(str[0] as uint8);
    owns pb->buf[0u64..(pb->size as uint64)];
    let init_bpos: uint64;
    requires init_bpos == pb->bpos as uint64;
    ensures result == 0;
    ensures pb->buf == old(pb->buf);
    ensures pb->size == old(pb->size);
    ensures bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64));
    ensures (old(str[0]) as uint8 == 47u8 and (flags & 16) != 0) implies pb->bpos == old(pb->bpos) + 1;
    ensures (old(str[0]) as uint8 == 47u8 and (flags & 16) != 0) implies pb->buf[init_bpos] == '/';
    ensures (old(str[0]) as uint8 == 47u8 and (flags & 16) != 0) implies pb->buf[pb->bpos as uint64] == '\0';
    ensures not (old(str[0]) as uint8 == 47u8 and (flags & 16) != 0) implies pb->bpos == old(pb->bpos) + 2;
    ensures not (old(str[0]) as uint8 == 47u8 and (flags & 16) != 0) implies pb->buf[init_bpos] == '\\';
    ensures not (old(str[0]) as uint8 == 47u8 and (flags & 16) != 0) implies pb->buf[pb->bpos as uint64] == '\0';
    ensures old(str[0]) as uint8 == 8u8 implies pb->buf[init_bpos + 1u64] == 'b';
    ensures old(str[0]) as uint8 == 10u8 implies pb->buf[init_bpos + 1u64] == 'n';
    ensures old(str[0]) as uint8 == 13u8 implies pb->buf[init_bpos + 1u64] == 'r';
    ensures old(str[0]) as uint8 == 9u8 implies pb->buf[init_bpos + 1u64] == 't';
    ensures old(str[0]) as uint8 == 12u8 implies pb->buf[init_bpos + 1u64] == 'f';
    ensures old(str[0]) as uint8 == 34u8 implies pb->buf[init_bpos + 1u64] == '"';
    ensures old(str[0]) as uint8 == 92u8 implies pb->buf[init_bpos + 1u64] == '\\';
    ensures (old(str[0]) as uint8 == 47u8 and (flags & 16) == 0) implies pb->buf[init_bpos + 1u64] == '/';
} by {
    reveal(simple_escape_byte(str[0] as uint8));
    if (flags & 16) != 0 {
        if (str[0] as uint8) == 8u8 {
            step_until(function.exit);
            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
            close();
        } else {
            if (str[0] as uint8) == 10u8 {
                step_until(function.exit);
                reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                close();
            } else {
                if (str[0] as uint8) == 13u8 {
                    step_until(function.exit);
                    reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                    close();
                } else {
                    if (str[0] as uint8) == 9u8 {
                        step_until(function.exit);
                        reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                        close();
                    } else {
                        if (str[0] as uint8) == 12u8 {
                            step_until(function.exit);
                            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                            close();
                        } else {
                            if (str[0] as uint8) == 34u8 {
                                step_until(function.exit);
                                reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                                close();
                            } else {
                                if (str[0] as uint8) == 92u8 {
                                    step_until(function.exit);
                                    reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                                    close();
                                } else {
                                    step_until(function.exit);
                                    reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                                    close();
                                }
                            }
                        }
                    }
                }
            }
        }
    } else {
        if (str[0] as uint8) == 8u8 {
            step_until(function.exit);
            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
            close();
        } else {
            if (str[0] as uint8) == 10u8 {
                step_until(function.exit);
                reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                close();
            } else {
                if (str[0] as uint8) == 13u8 {
                    step_until(function.exit);
                    reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                    close();
                } else {
                    if (str[0] as uint8) == 9u8 {
                        step_until(function.exit);
                        reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                        close();
                    } else {
                        if (str[0] as uint8) == 12u8 {
                            step_until(function.exit);
                            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                            close();
                        } else {
                            if (str[0] as uint8) == 34u8 {
                                step_until(function.exit);
                                reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                                close();
                            } else {
                                if (str[0] as uint8) == 92u8 {
                                    step_until(function.exit);
                                    reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                                    close();
                                } else {
                                    step_until(function.exit);
                                    reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
                                    close();
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
