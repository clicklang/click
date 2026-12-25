st_addr	T-REF F-REF v=9	tactic error: | `st_addr_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | missing resource fact `owns x[0..1]` | C operation | "t.c"::static(0) = 9 | C statement at st_addr_t.md:3:53 | `x = 9;` | refused by: implicit step (implicit tail) | tactic: step | required evidence: owns x[0..1] | --> /tmp/claude-0/s/5
st_addr2	T-REF F-REF v=24	tactic error: | `st_addr2_t.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | pointer arithmetic left the pointed-to object | operation | `"t.c"::static(1)[-1]` | C statement at st_addr2_t.md:3:67 | `return p[-1] * 10 + p[1];` | refused by: implicit step (implicit tail) | tactic: step | --> /tmp/claude-0/s/559362
st_addr3	T-REF F-REF v=2	unsuccessful search: | `st_addr3_t.md:7:14 (in f)` tactic 0 | `step()` requires an explicit prerequisite proof (pointer subtraction requires both pointers in one object, at a distance that fits ptrdiff_t (C11 6.5.6p9)) | C statement at st_addr3_t.md:3:90 | `return (int)(q - p);` | unproved obligation | `defined(("t.c"::static(2)
st_self	T-REF F-REF v=5	syntax error: | failed to parse C source `t.c` | st_self_t.md:3 | aggregate pointer initializers currently support only the null pointer literal | 
st_cyc	T-REF F-REF v=21	syntax error: | failed to parse C source `t.c` | st_cyc_t.md:3 | aggregate pointer initializers currently support only the null pointer literal | 
st_loc	T-REF F-REF v=67	tactic error: | `st_loc_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | cannot execute call to `g` | the sidecar states no contract for it; state one, as a function this sidecar verifies or as an `extern` declaration | C operation | g() | C statement at st_loc_t.md:3:88 | `int a = g();` | refused by: implici
st_field	T-REF F-REF v=8	tactic error: | `st_field_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | missing resource fact `owns s.b` | C operation | *byte_offset("t.c"::static(0), 4) = 8 | C statement at st_field_t.md:3:95 | `s.b = 8;` | refused by: implicit step (implicit tail) | tactic: step | required evidence: owns s.b | --> /tmp
st_str	T-REF F-REF v=25701	tactic error: | `st_str_t.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | pointer arithmetic left the pointed-to object | operation | `load<int8*>(("t.c"::static(0) + 1))[1]` | C statement at st_str_t.md:3:63 | `return t[1][1] * 256 + t[2][0];` | refused by: implicit step (implicit tail) | tactic: step | --> /t
st_strarr	T-REF F-REF v=99	syntax error: | failed to parse C source `t.c` | st_strarr_t.md:3 | expected `{`, got string literal with 3 bytes | 
st_strtrunc	T-REF F-REF v=98	syntax error: | failed to parse C source `t.c` | st_strtrunc_t.md:3 | expected `{`, got string literal with 2 bytes | 
st_desig	T-REF F-REF v=12045	unsuccessful search: | `st_desig_t.md:7:14 (in f)` tactic 0 | `step()` requires proof excluding signed overflow | C statement at st_desig_t.md:3:61 | `return a[0]*10000 + a[1]*1000 + a[2]*100 + a[3]*10 + a[4];` | unproved obligation | `(to_integer((a[0] as int32)) * 10000) <= 2147483647 and (to_integer((a[0] as int32)) * 10000) 
st_desigover	T-REF F-REF v=193	syntax error: | failed to parse C source `t.c` | st_desigover_t.md:3 | duplicate designator for file-scope scalar array `a[1]` | 
st_desigfield	T-REF F-REF v=123	unsuccessful search: | `st_desigfield_t.md:7:14 (in f)` tactic 0 | `step()` requires proof excluding signed overflow | C statement at st_desigfield_t.md:3:93 | `return s.a*100 + s.b*10 + s.c;` | unproved obligation | `(to_integer(("t.c"::static(0).a as int32)) * 100) <= 2147483647 and (to_integer(("t.c"::static(0).a as int32)) *
st_nested	T-REF F-REF v=43	syntax error: | failed to parse C source `t.c` | st_nested_t.md:3 | aggregate array elements require nested `{...}` initializer groups | 
st_sizeof	T-REF F-REF v=3	syntax error: | failed to parse C source `t.c` | st_sizeof_t.md:3 | use of undeclared identifier `sizeof` | 
st_enum	T-REF F-REF v=51	syntax error: | failed to parse C source `t.c` | st_enum_t.md:3 | expected positive file-scope array length, got identifier `C` | 
st_neg	T-REF F-REF v=199	unsuccessful search: | `ensures result == 199` failed for `st_neg_t.md:7:14 (in f)` path 0 | unclosed goal | result == 199; left side evaluated to u[0] as int32 + v[0] as int32, right side evaluated to 199 | goal: to_integer(u[0] as int32 + v[0] as int32) == 199 | --> /tmp/claude-0/s/559362094638/scratchpad/p16/run/st_neg_t.md:7
st_flt	T-REF F-REF v=3	syntax error: | failed to parse C source `t.c` | st_flt_t.md:3 | global initializers currently support only integer constant expressions | 
st_bool	T-REF F-REF v=11	syntax error: | failed to parse C source `t.c` | st_bool_t.md:3 | global initializers currently support only integer literals | 
st_cond	T-REF F-REF v=2	unsuccessful search: | `ensures result == 2` failed for `st_cond_t.md:7:14 (in f)` path 0 | unclosed goal | result == 2; left side evaluated to n[0], right side evaluated to 2; `n[0]` may have changed since earlier in this function | a declaration in between added storage to the state. | supplemental history explanation | This d
st_shift	T-REF F-REF v=4	unsuccessful search: | `ensures result == 4` failed for `st_shift_t.md:7:14 (in f)` path 0 | unclosed goal | result == 4; left side evaluated to n[0] as uint32, right side evaluated to 4 | goal: n[0] as uint32 == 4u32 | --> /tmp/claude-0/s/559362094638/scratchpad/p16/run/st_shift_t.md:7:1 | 7 | int32 f() {  ensures result == 4; 
st_ptrbool	T-REF F-REF v=1	syntax error: | failed to parse C source `t.c` | st_ptrbool_t.md:3 | global initializers currently support only integer literals | 
st_ptrptr	T-REF F-REF v=6	tactic error: | `st_ptrptr_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | missing resource fact `owns old(q[0])[0..1]` | C operation | *"t.c"::static(2) = &"t.c"::f.static(0) | C statement at st_ptrptr_t.md:3:92 | `*q = &y;` | refused by: implicit step (implicit tail) | tactic: step | required evidence: own
st_locshadow	T-REF F-REF v=45	tactic error: | `st_locshadow_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | missing resource fact `views old(p[0])[0..1]` | C operation | return ((*"t.c"::f.static(0) * 10) + "t.c"::f.local(0)) | C statement at st_locshadow_t.md:3:64 | `return *p * 10 + x;` | refused by: implicit step (implicit tail) | tac
st_shadow2	T-REF F-REF v=5	tactic error: | `st_shadow2_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | missing resource fact `views old(p[0])[0..1]` | C operation | return *"t.c"::f.static(1) | C statement at st_shadow2_t.md:3:71 | `return *p;` | refused by: implicit step (implicit tail) | tactic: step | required evidence: views p[0][
st_extern	T-REF F-REF v=4	syntax error: | failed to parse C source `t.c` | st_extern_t.md:3 | expected `(`, got `;` | 
st_block	T-REF F-REF v=211	tactic error: | `st_block_t.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | signed overflow | operation | `"t.c"::f.static(0) + 1` | C statement at st_block_t.md:3:46 | `n++;` | refused by: implicit step (implicit tail) | tactic: step | --> /tmp/claude-0/s/559362094638/scratchpad/p16/run/st_block_t.md:7:1 | 7 |
loc_self	T-ok F-REF v=4	
loc_desig	T-REF F-REF v=34	syntax error: | failed to parse C source `t.c` | loc_desig_t.md:3 | expected expression, got `[` | 
loc_strinit	T-REF F-REF v=97	syntax error: | failed to parse C source `t.c` | loc_strinit_t.md:3 | expected `{`, got string literal with 2 bytes | 
loc_order	T-ok F-REF v=12	
loc_union	T-REF F-REF v=4	syntax error: | failed to parse C source `t.c` | loc_union_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
fp_tab	T-REF F-REF v=4	syntax error: | failed to parse C source `t.c` | fp_tab_t.md:3 | expected global name, got `(` | 
fp_tab2	T-REF F-REF v=21	syntax error: | failed to parse C source `t.c` | fp_tab2_t.md:3 | expected global name, got `(` | 
fp_des	T-REF F-REF v=105	syntax error: | failed to parse C source `t.c` | fp_des_t.md:3 | expected global name, got `(` | 
fp_loc	T-REF F-REF v=73	syntax error: | failed to parse C source `t.c` | fp_loc_t.md:3 | expected `)`, got `[` | 
fp_struct	T-REF F-REF v=9	tactic error: | `fp_struct_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | cannot verify call | no contract fact for the function pointer `((("t.c"::static(0) as (uint8 *)) + ((1 as int64) * 16i64)) as (struct O *))->op` with this call signature | C operation | the function pointer->op(load<int32>(byte_offse
fp_cond	T-REF F-REF v=5	syntax error: | failed to parse C source `t.c` | fp_cond_t.md:3 | function calls currently require an identifier or function pointer | 
fp_deref	T-REF F-REF v=5	syntax error: | failed to parse C source `t.c` | fp_deref_t.md:3 | function calls currently require an identifier or function pointer | 
fp_eq	T-REF F-REF v=10	tactic error: | `fp_eq_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | type mismatch | C operation | return (((p == &"t.c"::sub) * 10) + (p == &"t.c"::add)) | C statement at fp_eq_t.md:3:182 | `return (p == sub) * 10 + (p == add);` | refused by: implicit step (implicit tail) | tactic: step | --> /tmp/claude-
fp_self	T-REF F-REF v=3	syntax error: | failed to parse C source `t.c` | fp_self_t.md:3 | expected global name, got `(` | 
fp_ret	T-REF F-REF v=42	syntax error: | failed to parse C source `t.c` | fp_ret_t.md:3 | function-pointer return values need nested callback ABI metadata | 
fp_argconv	T-REF F-REF v=299	syntax error: | failed to parse C source `t.c` | fp_argconv_t.md:3 | expected global name, got `(` | 
fp_retconv	T-REF F-REF v=256	syntax error: | failed to parse C source `t.c` | fp_retconv_t.md:3 | expected global name, got `(` | 
un_low	T-REF F-REF v=-124	syntax error: | failed to parse C source `t.c` | un_low_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_part	T-REF F-REF v=512	syntax error: | failed to parse C source `t.c` | un_part_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_ptr	T-REF F-REF v=258	syntax error: | failed to parse C source `t.c` | un_ptr_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_smaller	T-REF F-REF v=1	syntax error: | failed to parse C source `t.c` | un_smaller_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_float	T-REF F-REF v=63	syntax error: | failed to parse C source `t.c` | un_float_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_bool	T-REF F-REF v=1	syntax error: | failed to parse C source `t.c` | un_bool_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_copy	T-REF F-REF v=5	syntax error: | failed to parse C source `t.c` | un_copy_t.md:3 | tagged union locals are not supported; access an active scalar member through a struct pointer | 
un_struct	T-REF F-REF v=11	syntax error: | failed to parse C source `t.c` | un_struct_t.md:3 | struct-by-value union `#anonymous-union:t.c:7` contains members whose typed copy is not yet supported | 
un_anon	T-REF F-REF v=458753	syntax error: | failed to parse C source `t.c` | un_anon_t.md:3 | expected union field name, got `;` | 
as_val	T-ok F-REF v=44	
as_val2	T-REF F-REF v=-126	syntax error: | failed to parse C source `t.c` | as_val2_t.md:3 | expected `)`, got `+=` | 
as_val3	T-ok F-REF v=-128	
as_val4	T-ok F-REF v=255000	
as_val5	T-ok F-REF v=10	
as_val6	T-REF F-REF v=11	syntax error: | failed to parse C source `t.c` | as_val6_t.md:3 | expected `)`, got `+=` | 
as_bf	T-REF F-REF v=497	syntax error: | failed to parse C source `t.c` | as_bf_t.md:3 | assignment expressions require a supported scalar variable or struct field target | 
as_bfinc	T-REF F-REF v=771	syntax error: | failed to parse C source `t.c` | as_bfinc_t.md:3 | expression updates require a named scalar lvalue | 
as_bfprom	T-ok F-REF v=1	
as_bfprom32	T-ok F-REF v=0	
as_bfneg	T-ok F-REF v=-2	
as_bfshift	T-REF F-REF v=1 DIFF	syntax error: | failed to parse C source `t.c` | as_bfshift_t.md:3 | this bit-field layout requires unqualified signed or unsigned int members | 
as_ptrinc	T-ok F-REF v=138	
as_idx	T-ok F-REF v=111	
as_idx2	T-ok F-REF v=20	
as_charidx	T-REF F-REF v=22	tactic error: | `as_charidx_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | pointer operation has no known pointee type | C operation | return ((p[i] * 10) + i[p]) | C statement at as_charidx_t.md:3:73 | `return p[i] * 10 + i[p];` | refused by: implicit step (implicit tail) | tactic: step | --> /tmp/claude-0
sizeof_eff	T-ok F-REF v=41	
sizeof_t	T-ok F-REF v=1441	
sizeof_neg	T-ok F-REF v=0	
chlit	T-REF F-REF v=-126	syntax error: | failed to parse C source `t.c` | chlit_t.md:3 | character literals must contain exactly one byte | 
hexlit	T-ok F-REF v=11	
neglit	T-ok F-REF v=11	
sw_long	T-REF F-REF v=2	tactic error: | type mismatch | C statement at sw_long_t.md:3:37 | `switch (x) { case 0: return 1; default: return 2; }` | refused by: implicit step (implicit tail) | tactic: step | --> /tmp/claude-0/s/559362094638/scratchpad/p16/run/sw_long_t.md:7:1 | 7 | int32 f() {  ensures result == 2; } | | ^^^^^ | To get a trace: | click v
sw_narrow	T-ok F-REF v=2	
sw_conv	T-ok F-REF v=1	
sw_into	T-REF F-REF v=110	syntax error: | failed to parse C source `t.c` | sw_into_t.md:3 | expected statement, got identifier `case` | 
sw_skipinit	T-REF F-REF v=4	syntax error: | failed to parse C source `t.c` | sw_skipinit_t.md:3 | a `switch` body must begin with a `case` or `default` label | 
sw_loop	T-ok F-REF v=6	
sw_range	T-REF F-REF v=1	syntax error: | failed to parse C source `t.c` | sw_range_t.md:3 | expected `:`, got `...` | 
sw_dead	T-REF F-REF v=3	syntax error: | failed to parse C source `t.c` | sw_dead_t.md:3 | a `switch` body must begin with a `case` or `default` label | 
sw_bool	T-ok F-REF v=10	
cond_type	T-ok F-REF v=1	
cond_type2	T-ok F-REF v=1	
cond_type3	T-ok F-REF v=199	
cond_ptr	T-REF F-REF v=17	tactic error: | `cond_ptr_t.md:7:14 (in f)` tactic 0 | `step()` could not verify C operation | pointer operation has no known pointee type | C operation | *c ? &a | &b = 7 | C statement at cond_ptr_t.md:3:40 | `*(c ? &a : &b) = 7;` | refused by: implicit step (implicit tail) | tactic: step | --> /tmp/claude-0/s/559362094638/scra
cond_omit	T-REF F-REF v=51	syntax error: | failed to parse C source `t.c` | cond_omit_t.md:3 | expected expression, got `:` | 
cond_struct	T-REF F-REF v=2	syntax error: | failed to parse C source `t.c` | cond_struct_t.md:3 | embedded struct fields are only supported through member access or whole-struct lvalue copies; struct values are not scalar expressions, and tagged union values are not runtime aggregates | 
comma_lv	T-REF F-REF v=6	syntax error: | failed to parse C source `t.c` | comma_lv_t.md:3 | expected `)`, got `,` | 
comma_dec	T-REF F-REF v=8	syntax error: | failed to parse C source `t.c` | comma_dec_t.md:3 | expected `)`, got `,` | 
stmt_expr	T-ok F-REF v=26	
shift_t	UB-REF	tactic error: | `shift_t_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | signed overflow | operation | `c << 24` | C statement at shift_t_u.md:3:38 | `return (c << 24 >> 24 == c) +
shift_neg	T-ok F-REF v=-4	
shift_lt	UB-REF	tactic error: | `shift_lt_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | signed overflow | operation | `1 << 31` | C statement at shift_lt_u.md:3:15 | `return (1 << 31 < 0) + 0;` 
shift_type	T-ok F-REF v=4	
shift_u	T-ok F-REF v=1	
shift_over	UB-REF	tactic error: | `shift_over_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | invalid shift | operation | `a << 32` | C statement at shift_over_u.md:3:26 | `return a << 32;` | refuse
shift_negc	UB-REF	tactic error: | `shift_negc_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | invalid shift | operation | `a >> n` | C statement at shift_negc_u.md:3:38 | `return a >> n;` | refused 
shift_overL	T-ok F-REF v=1	
shift_asg	T-ok F-REF v=0	
shift_asg31	UB-REF	tactic error: | `shift_asg31_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | invalid shift | operation | `c << 32` | C statement at shift_asg31_u.md:3:36 | `c <<= 32;` | refused by
shift_su	T-ok F-REF v=-873	
mul_us	UB-REF	tactic error: | `mul_us_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | signed overflow | operation | `a * a` | C statement at mul_us_u.md:3:41 | `return (a * a) != 0;` | refused b
div_neg	T-ok F-REF v=1	
div_neg2	T-ok F-REF v=-31	
div_ov	UB-REF	tactic error: | `div_ov_u.md:7:14 (in f)` tactic 0 | `step()` produced undefined behavior | signed overflow (INT_MIN / -1 is the one int32 division or remainder that overflows) | operation | `a % b` |
div_ovs	T-ok F-REF v=-32768	
not_t	T-ok F-REF v=0	
not_t2	T-ok F-REF v=1	
cmp_uc	T-ok F-REF v=1	
cmp_ui	T-ok F-REF v=0	
cmp_mix	T-ok F-REF v=10	
cmp_long	T-ok F-REF v=1	
cmp_chain	T-ok F-REF v=11	
