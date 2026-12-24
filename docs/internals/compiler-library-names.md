# Library names compilers know

GCC and Clang recognize many C library functions by name and lowered type. They
replace a call with their own code, or keep the call and assume what the
library's function does. `src/languages/c/syntax/compiler_builtins.rs` lists the
names and types seen to do either. The C front end and the C++ exporter refuse
an external definition the table matches; the Rust front end refuses
`#[no_mangle]` and `#[export_name]` for the names at any type, and for the
symbols that Rust's `std` imports.

The table was measured with GCC 13.3, Clang and LLVM 18.1 and Rust 1.98.1 on x86-64
Linux. Nothing in the gate runs these commands. To measure again for another
compiler:

1. Collect candidate names: the strings of `libLLVM.so` around `unsetenv`, where
   LLVM keeps its library names, and the exports of `libc.so.6` and `libm.so.6`.
2. Find which of them LLVM knows, and at which types. Declare each name at every
   signature of up to four `ptr`, `i32`, `i64`, `float` and `double` parameters,
   and see which declarations gain attributes:

   ```sh
   echo 'declare i32 @remove(ptr)' | opt -S -passes=inferattrs
   ```

   `nocapture`, `readonly`, `memory(...)`, `noalias` or `returned` puts the name
   in the table. `nofree` and `nounwind` alone do not.
3. Find what each compiler does with a call. Compile a caller that stores to
   its arguments and to globals around two calls, once with the name and once
   with an unknown one, at -O0, -O1, -O2, -O3 and -Os. If the assembly differs
   beyond the name, the pair goes in the table:

   ```sh
   gcc -O2 -w -S -o - caller.c
   clang -O2 -w -S -o - caller.c
   ```
4. Find the calls a compiler writes itself, which go in `ANY_TYPE`: compile
   calls of the library functions Click supports, and loops, and look for calls
   the source does not contain.
5. List what Rust's `std` imports: `nm -u` on the toolchain's `libstd`, `liballoc`,
   `libcore`, `libcompiler_builtins`, `libpanic_unwind` and `libunwind`
   archives, without the mangled names.

Records passed or returned by value are not measured one by one. A record becomes
up to two scalars or a pointer, so it matches any entry it could lower to.
