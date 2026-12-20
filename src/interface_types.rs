use click_kernel::TypeId;
// Interning a source node also records its rank-erased child in the kernel
// table. Projection of a pointer, array or slice then follows one edge, even
// for deeply nested types. The kernel never depends on a source-language type.
click_kernel::type_constructors!(crate::languages::interface::InterfaceType,
    Char(crate::languages::c::target::PlainChar::Signed),
    Char(crate::languages::c::target::PlainChar::Unsigned),
    Int64(crate::languages::c::target::LongRank::Long),
    Int64(crate::languages::c::target::LongRank::LongLong),
    UInt64(crate::languages::c::target::LongRank::Long),
    UInt64(crate::languages::c::target::LongRank::LongLong);
    TypeId<crate::kernel::ProgramType>,
    |ty: crate::languages::interface::InterfaceType| ty.to_kernel_type().intern()
);

#[cfg(test)]
mod tests {
    use crate::kernel::{ProgramType, program_type_spelling};
    use crate::languages::c::target::LongRank;
    use crate::languages::interface::{CallbackInterface, CallbackParameter, InterfaceType};

    #[test]
    fn a_declarator_keeps_its_tag_kind_depth_and_array_bounds() {
        let node = InterfaceType::struct_type("node");
        let cells = node.ptr().array(3);
        let cursor = cells.ptr();
        assert_ne!(cursor, node.ptr().ptr().array(3));
        assert_ne!(cursor, node.ptr().array(4).ptr());
        assert_ne!(node.ptr(), InterfaceType::union_type("node").ptr());
        assert_ne!(node.ptr(), InterfaceType::struct_type("other").ptr());
        assert_ne!(node.ptr(), InterfaceType::Int32.ptr());
        assert_eq!(
            cursor.pointee().unwrap().array_parts(),
            Some((node.ptr(), 3))
        );
        let kernel = cursor.to_kernel_type();
        assert_eq!(
            kernel,
            ProgramType::struct_type("node").ptr().array(3).ptr()
        );
        assert_eq!(kernel.pointee_width(), Some(24));
        assert_eq!(InterfaceType::from(kernel), cursor);
        assert_eq!(cursor.c_spelling(), "struct node *(*)[3]");
        assert_eq!(program_type_spelling(kernel), "struct node*(*)[3]");
        // Pointers to incomplete records have a known width, the records do not.
        assert_eq!(node.ptr().to_kernel_type().pointee_width(), None);
        assert_eq!(node.ptr().ptr().to_kernel_type().pointee_width(), Some(8));
    }

    #[test]
    fn nested_arrays_preserve_rows_and_checked_storage_extents() {
        use crate::kernel::ProgramType;
        let element = ProgramType::struct_type("node").ptr();
        let table = element.array_with_shape(&[2, 3]);
        assert_eq!(table.array_shape(), Some(vec![2, 3]));
        assert_eq!(table.array_parts(), Some((element.array(3), 2)));
        assert_eq!(table.pointee_type(), None);
        assert_eq!(table.subscript_type(), Some(element.array(3)));
        assert_eq!(table.ptr().subscript_type(), Some(table));
        assert_eq!(table.index_strides(), Some(vec![3, 1]));
        assert_eq!(
            element.array(3).ptr().index_strides(),
            table.index_strides()
        );
        assert_eq!(table.ptr().index_strides(), Some(vec![6, 3, 1]));
        assert_eq!(element.ptr().index_strides(), Some(vec![1]));
        assert_eq!(element.ptr().indexed_leaf_type(), Some(element));
        assert_eq!(element.array(u32::MAX).array(2).ptr().index_strides(), None);
        assert_eq!(table.flat_array_parts(), Some((element, 6)));
        assert_ne!(table, element.array(6));
        assert_ne!(table, element.array(2).array(3));
        assert_eq!(
            table.array(5).ptr().array(2).flat_array_parts(),
            Some((table.array(5).ptr(), 2))
        );
        assert_eq!(element.array(u32::MAX).array(2).flat_array_parts(), None);
        assert_eq!(element.array(u32::MAX).ptr().pointee_width(), None);
        assert_eq!(element.array(u32::MAX).array(2).ptr().pointee_width(), None);
        assert_eq!(element.array(0).checked_byte_width(), Some(0));
        assert_eq!(
            ProgramType::UInt8.array(u32::MAX).ptr().pointee_width(),
            Some(u32::MAX)
        );
        assert_eq!(element.array(0).flat_array_parts(), Some((element, 0)));
    }

    #[test]
    fn slice_width_belongs_to_the_immediate_unsized_pointee() {
        let record = ProgramType::struct_type("entry");
        let view = record.ptr().slice().ptr();
        assert_eq!(view.slice_element(), Some(record.ptr()));
        assert_eq!(view.slice_data_type(), record.ptr().ptr());
        assert_eq!(view.byte_width(), 16);
        assert_eq!(view.abi_alignment(), 8);
        let cell = crate::kernel::AggregateLayout::holding_value(view);
        assert_eq!(cell.value_type(), Some(view));
        assert_eq!(cell.size_bytes(), 16);
        assert_eq!(cell.alignment_bytes(), 8);
        assert_eq!(cell.address_type(), view.ptr());
        assert_eq!(view.ptr().byte_width(), 8);
        assert_eq!(view.ptr().pointee_width(), Some(16));
        assert!(view.ptr().is_thin_pointer());
        assert_eq!(view.array(3).byte_width(), 48);
        assert_eq!(InterfaceType::from(view).to_kernel_type(), view);
        assert_eq!(
            InterfaceType::from(view).slice_data_type().to_kernel_type(),
            record.ptr().ptr()
        );
        assert_ne!(ProgramType::UInt8.slice().ptr(), ProgramType::Str.ptr());
        assert_eq!(
            ProgramType::Str.ptr().slice_data_type(),
            ProgramType::UInt8.ptr()
        );
        assert_eq!(ProgramType::Str.ptr().byte_width(), 16);
    }

    #[test]
    fn callback_types_project_rank_but_keep_tags_and_qualifiers() {
        let callback = |tag, rank, constant| {
            CallbackInterface::new(
                InterfaceType::struct_type(tag).ptr(),
                vec![CallbackParameter::new(
                    InterfaceType::Int64(rank).ptr(),
                    constant,
                )],
                false,
            )
            .pointer_type()
        };
        let a = callback("a", LongRank::Long, true);
        let b = callback("a", LongRank::LongLong, true);
        assert_ne!(a, b);
        assert_eq!(a.to_kernel_type(), b.to_kernel_type());
        assert_eq!(InterfaceType::from(a.to_kernel_type()), a);
        assert_ne!(
            a.to_kernel_type(),
            callback("b", LongRank::Long, true).to_kernel_type()
        );
        assert_ne!(
            a.to_kernel_type(),
            callback("a", LongRank::Long, false).to_kernel_type()
        );
        assert_eq!(
            b.callback().unwrap().parameters()[0].interface_type(),
            InterfaceType::Int64(LongRank::LongLong).ptr()
        );
        assert_eq!(b.ptr().pointee(), Some(b));
        assert_eq!(a.c_spelling(), "struct a * (*)(const long *)");
        assert_eq!(b.c_spelling(), "struct a * (*)(const long long *)");
        assert_eq!(
            b.array(3).c_spelling(),
            "struct a * (*[3])(const long long *)"
        );
        assert_eq!(
            program_type_spelling(b.to_kernel_type()),
            "struct a* (*)(const int64*)"
        );
        assert_eq!(
            program_type_spelling(b.ptr().to_kernel_type()),
            "struct a* (**)(const int64*)"
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("scaling_tests/types.rs");
}
