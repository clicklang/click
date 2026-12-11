# A file-scope pointer table holds string literals

The selected pointer reads the first byte of the second literal, as in
the [function-local version](string_get_size_unit_tables_are_static_string_pointer_tables.md).

```c filename=file_scope_table.c
static const char *const units_10[] = {
	"", "k", "M", "G", "T", "P", "E", "Z", "Y",
};

char first_letter(int i)
{
	return units_10[i][0];
}
```

```click
verifying "file_scope_table.c";

char first_letter(int32 i) {
    requires i == 1;
    ensures result == 107;
}
```

```expect
pass
```
