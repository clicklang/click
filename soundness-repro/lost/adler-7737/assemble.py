import re,sys,os
root,out=sys.argv[1:3]
src=open(f"{root}/tests/rust_import/adler2_helpers.rs").read()
C={n:open(f"{root}/tests/rust_import/{p}").read() for n,p in re.findall(r'const (\w+): &str =\s*include_str!\("([^"]+)"\)',src)}

c=C["SMALL_BATCH_COMPUTE"]; has=lambda s:s in c
def w(n,*s): return C[n] if any(has(x) for x in s) else ""
helper=C["HELPERS"].split("// Empty-input boundary",1)[0]
IB=C["ITERATOR_BOUNDS"].removeprefix('import "bounds.click";\n')
parts=[helper,w("COMMON_ADLER_SPEC","adler_spec_one(","adler_four_byte_result_spec(","adler_serial_","adler_spec_a(","adler_spec_b("),
 w("FOUR_BYTE_SPEC","adler_four_byte_result_spec("),w("SERIAL_TAIL_SPEC","adler_serial_"),w("LANE_STATE","adler_lane_a(","adler_lane_b("),
 w("VECTOR_PREFIX","adler_native_four_lane_a_prefix_step("),w("BATCH_PREFIX","adler_native_deferred_b_step("),w("RECOMBINATION","adler_recombine_"),
 (C["BOUNDS"]+"\n"+IB) if has("adler_lane_iterator_") else "",w("SMALL_PARTITION","adler_small_tail_metadata("),w("GENERAL_PARTITION","adler_general_tail_metadata_u64("),
 w("TAIL_BOUNDS","adler_tail_iterator_step("),w("COUNT_BRIDGE","adler_count_"),w("BOUNDED_COUNT","adler_bounded_count"),w("REMAINDER_PREFIX","adler_empty_remainder_position("),c,
 C["HELPERS"].split("// Imported scalar constants",1)[1]]
assert not has("adler_spec_a_u64(")
open(out,"w").write("\n".join(parts)+"")
