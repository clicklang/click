# Returning the old value and writing the new one

Run `click verify examples/trait-dispatch` from the repository root. The
three programs implement an exchange. The caller learns both the return
value and the state of the cell after the call.

[The model](model.click) selects the new value by logical type.
`Replace<int32>` stores the supplied value. `Replace<uint32>` clears
the cell. Selecting a model grants no permission to write memory.

| Call | What the proof checks |
| --- | --- |
| [Click and C](callback.click) | `Swap<T>` requires ownership of the pointed-to cell. A theorem connects the address of `replace` to the signed contract. The indirect call uses that evidence. The unsigned caller takes a callback with a different write guarantee. |
| [C++](slot.click) | The virtual interface specifies the change to `held(this)`. The override proves it for `Cell::value`. After the call through `Slot&`, the concrete caller recovers the updated cell. |
| [Rust](cell.click) | The trait specifies the same state change. The implementation proves it on `Cell`, and the caller sees the write when the mutable borrow through `&mut dyn Slot` ends. |

Click reports the abstract C++ and Rust method contracts as external
assumptions for dispatch. It checks the provided implementations separately.
The C caller `reset` requires its unsigned callback contract from its caller.
