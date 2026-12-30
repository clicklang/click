//! Parsing array, aggregate and struct initializers, with designators and zero-filled remainders.

use super::*;

// Explicit initializers and implicit zero stores use the same field layout.
// Only explicit initializers require a matching brace group.
enum FieldShape {
    StructArray(&'static str, Vec<u32>, u32),
    Struct(&'static str),
    ScalarArray(InterfaceType, Vec<u32>),
    Scalar,
}

fn field_shape(field: &RecordField) -> FieldShape {
    let ty = field.interface_type;
    if let Some(shape) = ty.array_shape() {
        let element = ty.without_array_bounds();
        if let Some(name) = element.struct_name() {
            return FieldShape::StructArray(
                name,
                shape,
                field
                    .array_element_width()
                    .expect("validated struct array width"),
            );
        }
        return FieldShape::ScalarArray(element, shape);
    }
    ty.struct_name()
        .map_or(FieldShape::Scalar, FieldShape::Struct)
}

impl Parser {
    fn initializer_shape(&self, field: &RecordField) -> Result<FieldShape, CSyntaxError> {
        let shape = field_shape(field);
        if self.peek() != Some(&Token::LBrace) {
            let message = match shape {
                FieldShape::StructArray(..) => {
                    "embedded struct array initializers require nested `{...}` groups"
                }
                FieldShape::Struct(_) => {
                    "embedded struct initializers require a nested `{...}` group"
                }
                FieldShape::ScalarArray(..) => {
                    "inline scalar array initializers require a nested `{...}` group"
                }
                FieldShape::Scalar => return Ok(shape),
            };
            return Err(self.error_here(message));
        }
        Ok(shape)
    }

    /// The stores of an automatic scalar array's initializer. When `compact`
    /// (the object is not volatile), the declaration can zero-fill the
    /// array instead of one store per element: the zero fill is returned
    /// with the stores of the elements the initializer writes, which are
    /// then all that follows the declaration. Otherwise every element is
    /// stored, the unwritten ones with the zero initializer.
    pub(super) fn parse_local_array_initializer(
        &mut self,
        name: &BindingName,
        interface_type: InterfaceType,
        compact: bool,
        constant: bool,
    ) -> Result<(Option<CZeroFill>, CStatement), CSyntaxError> {
        let (element_type, length) = interface_type.flat_array_parts().expect("validated array");
        let dimensions = interface_type.array_shape().expect("validated array");
        if dimensions.len() == 1
            && let Some(bytes) = self.try_parse_string_array_initializer_bytes(element_type)?
        {
            if bytes.len() > length as usize {
                return Err(self.error_here(format!(
                    "too many initializers for local array `{}[{length}]`",
                    name.source_name()
                )));
            }
            let written = bytes
                .into_iter()
                .enumerate()
                .map(|(index, byte)| (index as u32, character_byte_initializer(element_type, byte)))
                .collect();
            return self.finish_local_array_declaration(
                name,
                element_type,
                length,
                written,
                compact,
                constant,
            );
        }
        let mut written = Vec::new();
        let mut next = 0u32;
        self.parse_sparse_array_initializer_level(
            name.source_name(),
            &dimensions,
            &mut written,
            &mut next,
        )?;
        self.finish_local_array_declaration(name, element_type, length, written, compact, constant)
    }

    /// The initializers in one list are indeterminately sequenced (C11
    /// 6.7.9p23), and lowering stores them in element order. Refuses a list
    /// in which one element's update, or its call, may change a value another
    /// element reads or updates. Two calls or statement expressions, whose
    /// bodies may read anything, are accepted in element order.
    pub(super) fn validate_initializer_order<'a>(
        &self,
        values: impl Iterator<Item = &'a CExpression>,
    ) -> Result<(), CSyntaxError> {
        // The elements with some property: whether there is one, and which it
        // is when it is the only one.
        #[derive(Default)]
        struct Elements(Option<Option<usize>>);
        impl Elements {
            fn insert(&mut self, index: usize) {
                self.0 = Some(match self.0 {
                    None => Some(index),
                    Some(only) => only.filter(|only| *only == index),
                });
            }
            fn has_other_than(&self, index: usize) -> bool {
                self.0.is_some_and(|only| only != Some(index))
            }
        }
        let values = values.collect::<Vec<_>>();
        let mut updaters = BTreeMap::<BindingName, Elements>::new();
        let mut calls = Elements::default();
        // Updates that a call or a read through a pointer may reach, and
        // updates through a pointer.
        let mut reachable = Elements::default();
        let mut through_pointer = Elements::default();
        let mut stores_through_pointer = BTreeSet::new();
        for (index, value) in values.iter().enumerate() {
            if first_embedded_call_position(value).is_some() {
                calls.insert(index);
            }
            if first_assignment_position(value).is_none() {
                continue;
            }
            let mut updated = Vec::new();
            if !updated_names(value, &mut updated) {
                through_pointer.insert(index);
                stores_through_pointer.insert(index);
                reachable.insert(index);
            }
            crate::instrumentation::record_deterministic_work(updated.len());
            for name in updated {
                if self.name_is_addressable(&name) {
                    reachable.insert(index);
                }
                updaters.entry(name).or_default().insert(index);
            }
        }
        if calls.0.is_none() && updaters.is_empty() && through_pointer.0.is_none() {
            return Ok(());
        }
        for (index, value) in values.iter().enumerate() {
            let mut names = BTreeSet::new();
            crate::languages::c::address_taken::mentioned_names(value, &mut names);
            crate::instrumentation::record_deterministic_work(names.len() + 1);
            // `x++` reads only `x`, which no other element can change unless
            // something may point to it.
            let reads_changeable = match value {
                CExpression::ScalarUpdate { name, .. } => self.name_is_addressable(name),
                value => self.expression_reads_potentially_changed_value(value),
            };
            let calls_here = first_embedded_call_position(value).is_some();
            let reads_memory =
                expression_reads_runtime_value(value) && self.reread_storage_names(value).is_none();
            if names.iter().any(|name| {
                updaters
                    .get(name)
                    .is_some_and(|by| by.has_other_than(index))
            }) || reads_changeable
                && (calls.has_other_than(index) || through_pointer.has_other_than(index))
                || (reads_memory || calls_here || stores_through_pointer.contains(&index))
                    && reachable.has_other_than(index)
            {
                return Err(self.error_at_position(
                    values.iter().find_map(|value| {
                        first_embedded_call_position(value)
                            .or_else(|| first_assignment_position(value))
                    }),
                    "a side effect and a value it may change in one initializer list are not supported",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn finish_local_array_declaration(
        &self,
        name: &BindingName,
        element_type: InterfaceType,
        length: u32,
        mut written: Vec<(u32, CExpression)>,
        compact: bool,
        constant: bool,
    ) -> Result<(Option<CZeroFill>, CStatement), CSyntaxError> {
        self.validate_initializer_order(written.iter().map(|(_, value)| value))?;
        if !constant {
            return Ok(self.finish_local_array_initializer(
                name,
                element_type,
                length,
                written,
                compact,
            ));
        }

        for (_, expression) in &mut written {
            crate::instrumentation::record_deterministic_work(1);
            if self.expression_has_runtime_effect(expression)
                || self.expression_contains_lowerable_expression(expression)
            {
                return Err(self.error_here("const automatic array initializers require expressions without calls, updates, or separately lowered checks"));
            }
            let mut names = BTreeSet::new();
            super::super::address_taken::mentioned_names(expression, &mut names);
            if names.contains(name) {
                return Err(self.error_here("const automatic array initializers cannot refer to the array being initialized"));
            }
            convert_integer_constant(element_type, expression);
        }
        Ok((
            Some(CZeroFill {
                stride: element_type.abi_size_bytes(),
                count: length,
                cells: vec![(0, element_type, false, zero_initializer(element_type))].into(),
                written_elements: written.into(),
            }),
            CStatement::Skip,
        ))
    }

    /// Materialize already-parsed values only after the array's bound is
    /// complete. This is shared by explicit and inferred local array bounds.
    pub(super) fn finish_local_array_initializer(
        &self,
        name: &BindingName,
        element_type: InterfaceType,
        length: u32,
        mut written: Vec<(u32, CExpression)>,
        compact: bool,
    ) -> (Option<CZeroFill>, CStatement) {
        let zero = zero_initializer(element_type);
        for (_, value) in &mut written {
            convert_integer_constant(element_type, value);
        }
        // Each element of a volatile array object is a volatile lvalue.
        let volatile = self.variable_object_is_volatile(name);
        let base = self.linearized_array_base(CExpression::Variable(name.clone()));
        let store = |index: u32, value: CExpression| CStatement::Store {
            pointer: CExpression::Add(
                Box::new(base.clone()),
                Box::new(CExpression::Int32Literal(index)),
            ),
            value,
            value_type: Some(element_type),
            lvalue_class: None,
            volatile,
            pointee_constant: false,
            site: CSite::NONE,
        };
        // The declaration zero-fills the array, and only the written
        // elements that are not the zero initializer are stored after it.
        if compact {
            let written_stores = written
                .iter()
                .map(|(index, value)| store(*index, value.clone()))
                .collect::<Vec<_>>();
            if let Some(zero_fill) = CZeroFill::from_element_stores(
                name,
                element_type.abi_size_bytes(),
                length,
                &[store(0, zero.clone())],
            )
            .filter(|_| stores_do_not_read_the_object(name, &written_stores))
            {
                let stores = zero_fill.without_its_own_stores(name, written_stores);
                return (Some(zero_fill), statement_sequence(stores));
            }
        }

        let stores = (0u32..)
            .zip(dense_array_values(written, length, zero))
            .map(|(index, value)| store(index, value))
            .collect();
        (None, statement_sequence(stores))
    }

    /// The stores of an automatic struct array's initializer, zero-filled by
    /// the declaration when `compact` as for
    /// [`Self::parse_local_array_initializer`]: every element receives the
    /// zero stores an omitted element would, and only the listed fields that
    /// are not those zeros are stored after it.
    pub(super) fn parse_local_struct_array_initializer(
        &mut self,
        name: &BindingName,
        struct_name: &str,
        array_shape: &[u32],
        compact: bool,
    ) -> Result<(Option<CZeroFill>, CStatement), CSyntaxError> {
        if self.peek() != Some(&Token::LBrace) {
            return Err(self.error_here(
                "local struct array elements require nested `{...}` initializer groups",
            ));
        }
        let element_width = self
            .structs
            .get(struct_name)
            .expect("validated local struct array has a layout")
            .size_bytes();
        let zero_stores = if compact {
            self.zero_struct_initializer_level(CExpression::Variable(name.clone()), struct_name)?
        } else {
            Vec::new()
        };
        let zero_fill = compact
            .then(|| {
                let count = array_shape_element_count(array_shape)?;
                CZeroFill::from_element_stores(name, element_width, count, &zero_stores)
            })
            .flatten();
        let start = self.position;
        if let Some(zero_fill) = zero_fill {
            let stores = self.parse_embedded_struct_array_initializer_level(
                CExpression::Variable(name.clone()),
                struct_name,
                array_shape,
                0,
                0,
                element_width,
                false,
            )?;
            self.validate_initializer_order(stored_values(&stores))?;
            if stores_do_not_read_the_object(name, &stores) {
                let stores = zero_fill.without_its_own_stores(name, stores);
                return Ok((Some(zero_fill), statement_sequence(stores)));
            }
            // An initializer that reads the array keeps every store in
            // element order: parse it again with the omitted elements' zeros.
            self.position = start;
        }
        let stores = self.parse_embedded_struct_array_initializer_level(
            CExpression::Variable(name.clone()),
            struct_name,
            array_shape,
            0,
            0,
            element_width,
            true,
        )?;
        self.validate_initializer_order(stored_values(&stores))?;
        Ok((None, statement_sequence(stores)))
    }

    fn parse_scalar_array_field(
        &mut self,
        name: &str,
        dimensions: &[u32],
        element_type: InterfaceType,
    ) -> Result<impl Iterator<Item = (u32, CExpression)> + use<>, CSyntaxError> {
        let mut next = 0;
        let mut written = Vec::new();
        self.parse_sparse_array_initializer_level(name, dimensions, &mut written, &mut next)?;
        let values = dense_array_values(written, next, zero_initializer(element_type));
        Ok((0u32..).zip(values).map(move |(index, value)| {
            (
                field_element_offset(index, element_type.abi_size_bytes()),
                value,
            )
        }))
    }

    /// One brace level of a nested array initializer whose first element is
    /// flattened element `next`: each written element is appended to
    /// `values` with its flattened index, and `next` is left past the
    /// level's last element, written or not, so what the level leaves out
    /// costs nothing.
    pub(super) fn parse_sparse_array_initializer_level(
        &mut self,
        name: &str,
        dimensions: &[u32],
        values: &mut Vec<(u32, CExpression)>,
        next: &mut u32,
    ) -> Result<(), CSyntaxError> {
        self.parse_array_initializer_elements(
            name,
            Some(dimensions[0]),
            &dimensions[1..],
            values,
            next,
        )?;
        Ok(())
    }

    /// Parse each written expression once. An absent outer bound is inferred
    /// from the number of children; every trailing dimension remains fixed.
    /// The work and stored values follow the initializer, not omitted cells.
    pub(super) fn parse_array_initializer_elements(
        &mut self,
        name: &str,
        child_count: Option<u32>,
        inner_shape: &[u32],
        values: &mut Vec<(u32, CExpression)>,
        next: &mut u32,
    ) -> Result<u32, CSyntaxError> {
        let child_width = array_shape_element_count(inner_shape)
            .expect("validated array shape has a representable width");
        let start = *next;
        self.expect(Token::LBrace)?;
        let mut children = 0u32;
        if self.peek() != Some(&Token::RBrace) {
            loop {
                if child_count == Some(children) {
                    return Err(
                        self.error_here(format!("too many initializers for `{name}[{children}]`"))
                    );
                }
                if inner_shape.is_empty() {
                    values.push((*next, self.parse_expression()?));
                    *next = next.checked_add(1).ok_or_else(|| {
                        self.error_here(format!("array dimensions are too large for `{name}`"))
                    })?;
                } else {
                    if self.peek() != Some(&Token::LBrace) {
                        return Err(self.error_here(format!(
                            "nested initializer for `{name}` expects `{}` groups",
                            inner_shape.len()
                        )));
                    }
                    self.parse_array_initializer_elements(
                        name,
                        Some(inner_shape[0]),
                        &inner_shape[1..],
                        values,
                        next,
                    )?;
                }
                children = children.checked_add(1).ok_or_else(|| {
                    self.error_here(format!("array dimensions are too large for `{name}`"))
                })?;
                crate::instrumentation::record_deterministic_work(1);
                if !self.more_braced_items(format_args!("`{name}` initializer"))? {
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;

        let expected = child_count
            .unwrap_or(children)
            .checked_mul(child_width)
            .ok_or_else(|| {
                self.error_here(format!("array dimensions are too large for `{name}`"))
            })?;
        *next = start.checked_add(expected).ok_or_else(|| {
            self.error_here(format!("array dimensions are too large for `{name}`"))
        })?;
        Ok(children)
    }

    pub(super) fn parse_aggregate_initializer(
        &mut self,
        object_name: &str,
        struct_name: &str,
    ) -> Result<Vec<CAggregateInitializer>, CSyntaxError> {
        self.parse_aggregate_initializer_level(object_name, struct_name, 0)
    }

    pub(super) fn parse_aggregate_array_initializer(
        &mut self,
        object_name: &str,
        struct_name: &str,
        layout: &RecordLayout,
        length: u32,
    ) -> Result<Vec<CAggregateInitializer>, CSyntaxError> {
        self.parse_aggregate_array_initializer_with_bound(
            object_name,
            struct_name,
            layout,
            Some(length),
        )
        .map(|(_, initializer)| initializer)
    }

    pub(super) fn parse_aggregate_array_initializer_with_bound(
        &mut self,
        object_name: &str,
        struct_name: &str,
        layout: &RecordLayout,
        length: Option<u32>,
    ) -> Result<(u32, Vec<CAggregateInitializer>), CSyntaxError> {
        self.expect(Token::LBrace)?;
        let mut initializers = SubobjectInitializers::default();
        let mut next_element_index = 0u32;
        if self.peek() != Some(&Token::RBrace) {
            loop {
                let element_index = if self.peek() == Some(&Token::LBracket) {
                    let length = length.ok_or_else(|| {
                        self.error_here(
                            "inferred aggregate arrays require positional element initializers",
                        )
                    })?;
                    self.position += 1;
                    let index = self.parse_aggregate_array_designator(object_name, length)?;
                    self.expect(Token::Equal)?;
                    index
                } else {
                    if self.peek() == Some(&Token::Dot) {
                        return Err(self.error_here(
                            "aggregate array initializers support only array index designators",
                        ));
                    }
                    next_element_index
                };
                next_element_index = element_index.checked_add(1).ok_or_else(|| {
                    self.error_here("aggregate array initializer length overflows")
                })?;
                if length.is_some_and(|length| element_index >= length) {
                    return Err(self.error_here(format!(
                        "too many initializers for aggregate array `{object_name}`"
                    )));
                }
                if self.peek() != Some(&Token::LBrace) {
                    return Err(self.error_here(
                        "aggregate array elements require nested `{...}` initializer groups",
                    ));
                }
                let base_offset = element_index
                    .checked_mul(layout.size_bytes())
                    .ok_or_else(|| self.error_here("aggregate array initializer size overflows"))?;
                base_offset
                    .checked_add(layout.size_bytes())
                    .ok_or_else(|| self.error_here("aggregate array initializer size overflows"))?;
                initializers.set(
                    element_index,
                    self.parse_aggregate_initializer_level(object_name, struct_name, base_offset)?,
                );
                if !self.more_braced_items(format_args!(
                    "aggregate array initializer for `{object_name}`"
                ))? {
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;
        let length = length.unwrap_or(next_element_index);
        if length == 0 {
            return Err(
                self.error_here("inferred aggregate array requires a non-empty initializer")
            );
        }
        Ok((length, initializers.into_stores()))
    }

    fn parse_literal_designator_index(&mut self, kind: &str) -> Result<u32, CSyntaxError> {
        let index = match self.next() {
            Some(Token::Number(number)) => {
                let magnitude = parse_integer_literal_magnitude(&number).map_err(|reason| {
                    self.error_at_previous(format!(
                        "invalid {kind} designator index `{number}`: {reason}"
                    ))
                })?;
                u32::try_from(magnitude).map_err(|_| {
                    self.error_at_previous(format!(
                        "{kind} designator index `{number}` is out of range"
                    ))
                })?
            }
            Some(Token::CharLiteral(value)) => self.character_designator_index(value)?,
            Some(token) => {
                return Err(self.error_at_previous(format!(
                    "{kind} designators currently require integer literals, got {}",
                    token.describe()
                )));
            }
            None => {
                return Err(self.error_here(format!(
                    "{kind} designators currently require an integer literal"
                )));
            }
        };
        self.expect(Token::RBracket)?;
        Ok(index)
    }

    pub(super) fn parse_aggregate_array_designator(
        &mut self,
        object_name: &str,
        length: u32,
    ) -> Result<u32, CSyntaxError> {
        let index = self.parse_literal_designator_index("aggregate array")?;
        if index >= length {
            return Err(self.error_here(format!(
                "aggregate array designator index `{index}` is out of bounds for `{object_name}[{length}]`"
            )));
        }
        Ok(index)
    }

    pub(super) fn parse_aggregate_initializer_level(
        &mut self,
        object_name: &str,
        struct_name: &str,
        base_offset: u32,
    ) -> Result<Vec<CAggregateInitializer>, CSyntaxError> {
        let structs = self.structs.clone();
        let fields = structs
            .get(struct_name)
            .expect("validated aggregate initializer has a layout")
            .fields_in_order();

        self.expect(Token::LBrace)?;
        let mut initializers = SubobjectInitializers::default();
        let mut next_field_index = 0usize;
        if self.peek() != Some(&Token::RBrace) {
            loop {
                let field_index = if self.peek() == Some(&Token::Dot) {
                    self.position += 1;
                    let field_name = self.expect_ident("aggregate field name")?;
                    self.expect(Token::Equal)?;
                    let Some(index) = fields.iter().position(|(name, _)| *name == field_name)
                    else {
                        return Err(self.error_here(format!(
                            "unknown field `{field_name}` in `struct {struct_name}` initializer"
                        )));
                    };
                    index
                } else {
                    if self.peek() == Some(&Token::LBracket) {
                        return Err(self.error_here(
                            "struct aggregate initializers support only field designators",
                        ));
                    }
                    next_field_index
                };
                next_field_index = field_index
                    .checked_add(1)
                    .expect("validated aggregate field index");
                let Some((_, field)) = fields.get(field_index) else {
                    return Err(self
                        .error_here(format!("too many initializers for `struct {struct_name}`")));
                };
                initializers.set(
                    field_index,
                    self.parse_aggregate_initializer_field(object_name, base_offset, field)?,
                );
                if !self
                    .more_braced_items(format_args!("aggregate initializer for `{object_name}`"))?
                {
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;
        Ok(initializers.into_stores())
    }

    pub(super) fn parse_aggregate_initializer_field(
        &mut self,
        object_name: &str,
        base_offset: u32,
        field: &RecordField,
    ) -> Result<Vec<CAggregateInitializer>, CSyntaxError> {
        let field_offset = base_offset
            .checked_add(field.offset_bytes())
            .expect("validated aggregate initializer field offset");
        match self.initializer_shape(field)? {
            FieldShape::StructArray(struct_name, dimensions, element_width) => {
                return self.parse_embedded_struct_array_aggregate_initializer_level(
                    object_name,
                    struct_name,
                    &dimensions,
                    0,
                    0,
                    field_offset,
                    element_width,
                );
            }
            FieldShape::Struct(struct_name) => {
                return self.parse_aggregate_initializer_level(
                    object_name,
                    struct_name,
                    field_offset,
                );
            }
            FieldShape::ScalarArray(element_type, dimensions) => {
                let values =
                    self.parse_scalar_array_field("aggregate field", &dimensions, element_type)?;
                return values
                    .map(|(offset, value)| {
                        validate_aggregate_initializer(self, element_type, &value)?;
                        let offset = field_offset
                            .checked_add(offset)
                            .expect("validated aggregate initializer offset");
                        Ok(CAggregateInitializer::new(offset, element_type, value))
                    })
                    .collect();
            }
            FieldShape::Scalar => {}
        }
        let mut value = self.parse_expression()?;
        // A callback field takes a function address or the null pointer. The
        // field's own signature is the expected one, so the check is the same
        // one an assignment through a pointer already performs.
        if let Some(expected) = field.interface_type.callback() {
            self.validate_function_pointer_value(expected, &value)?;
            if !matches!(
                value,
                CExpression::Int32Literal(0) | CExpression::FunctionAddress(_)
            ) {
                return Err(self.error_here(
                    "aggregate callback initializers currently support only a function address or the null pointer literal",
                ));
            }
            return Ok(vec![CAggregateInitializer::new(
                field_offset,
                field.interface_type,
                value,
            )]);
        }
        self.reject_discarded_qualifier(
            field.interface_type,
            field.pointee_constant,
            false,
            &mut value,
        )?;
        validate_aggregate_initializer(self, field.interface_type, &value)?;
        Ok(vec![CAggregateInitializer::new(
            field_offset,
            field.interface_type,
            value,
        )])
    }

    pub(super) fn parse_embedded_struct_array_aggregate_initializer_level(
        &mut self,
        object_name: &str,
        struct_name: &str,
        dimensions: &[u32],
        depth: usize,
        flat_prefix: u32,
        element_offset: u32,
        element_width: u32,
    ) -> Result<Vec<CAggregateInitializer>, CSyntaxError> {
        let child_count = dimensions[depth];
        let child_width = array_shape_element_count(&dimensions[depth + 1..])
            .expect("validated embedded struct array initializer width");
        self.expect(Token::LBrace)?;
        let mut initializers = Vec::new();
        let mut child_index = 0u32;
        if self.peek() != Some(&Token::RBrace) {
            loop {
                if child_index == child_count {
                    return Err(
                        self.error_here("too many initializers for an embedded struct array")
                    );
                }
                let flat_index = flat_prefix
                    .checked_add(
                        child_index
                            .checked_mul(child_width)
                            .expect("validated embedded struct array initializer index"),
                    )
                    .expect("validated embedded struct array initializer index");
                let child_offset = element_offset
                    .checked_add(
                        flat_index
                            .checked_mul(element_width)
                            .expect("validated embedded struct array initializer offset"),
                    )
                    .expect("validated embedded struct array initializer offset");
                if depth + 1 == dimensions.len() {
                    if self.peek() != Some(&Token::LBrace) {
                        return Err(self.error_here(
                            "embedded struct array elements require nested `{...}` groups",
                        ));
                    }
                    initializers.extend(self.parse_aggregate_initializer_level(
                        object_name,
                        struct_name,
                        child_offset,
                    )?);
                } else {
                    if self.peek() != Some(&Token::LBrace) {
                        return Err(self.error_here(
                            "nested embedded struct array initializers require `{...}` groups",
                        ));
                    }
                    initializers.extend(
                        self.parse_embedded_struct_array_aggregate_initializer_level(
                            object_name,
                            struct_name,
                            dimensions,
                            depth + 1,
                            flat_index,
                            element_offset,
                            element_width,
                        )?,
                    );
                }
                child_index += 1;
                if !self.more_braced_items(format_args!(
                    "embedded struct array initializer for `{object_name}`"
                ))? {
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;
        Ok(initializers)
    }

    pub(super) fn parse_struct_value_initializer(
        &mut self,
        target: &BindingName,
        struct_name: &str,
    ) -> Result<CStatement, CSyntaxError> {
        let stores = self
            .parse_struct_initializer_level(CExpression::Variable(target.clone()), struct_name)?;
        Ok(statement_sequence(stores))
    }

    pub(super) fn parse_struct_initializer_level(
        &mut self,
        target_pointer: CExpression,
        struct_name: &str,
    ) -> Result<Vec<CStatement>, CSyntaxError> {
        let structs = self.structs.clone();
        let fields = structs
            .get(struct_name)
            .expect("validated struct initializer has a layout")
            .fields_in_order();

        self.expect(Token::LBrace)?;
        let mut stores = Vec::new();
        let mut field_index = 0usize;
        let mut has_designated_initializer = false;
        if self.peek() != Some(&Token::RBrace) {
            loop {
                if self.peek() == Some(&Token::Dot) {
                    has_designated_initializer = true;
                    let (designated_index, parent_pointer, field) = self
                        .parse_struct_field_designator(
                            target_pointer.clone(),
                            struct_name,
                            &fields,
                        )?;
                    stores.extend(self.parse_struct_initializer_field(parent_pointer, &field)?);
                    // C continues positional initialization after the
                    // top-level field selected by a designator. Nested field
                    // designators therefore advance past their outer field.
                    field_index = designated_index + 1;
                } else {
                    if self.peek() == Some(&Token::LBracket) {
                        return Err(self.error_here(
                            "array designators in struct initializers are not supported",
                        ));
                    }
                    let Some((_, field)) = fields.get(field_index) else {
                        return Err(self.error_here(format!(
                            "too many initializers for `struct {struct_name}`"
                        )));
                    };
                    stores.extend(
                        self.parse_struct_initializer_field(target_pointer.clone(), field)?,
                    );
                    field_index += 1;
                }
                if !self.more_braced_items(format_args!("`struct {struct_name}` initializer"))? {
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;

        if has_designated_initializer {
            // A designated initializer may arrive out of declaration order or
            // initialize only a nested leaf. Start from a complete zero value
            // so every omitted member has the same semantics as a positional
            // initializer, then apply explicit stores in source order.
            let mut zero_stores =
                self.zero_struct_initializer_level(target_pointer.clone(), struct_name)?;
            zero_stores.extend(stores);
            stores = zero_stores;
        } else {
            for (_, field) in fields.into_iter().skip(field_index) {
                stores.extend(self.zero_struct_initializer_field(target_pointer.clone(), field)?);
            }
        }
        Ok(stores)
    }

    /// Parses one or more `.field` designators for a struct initializer. The
    /// returned pointer addresses the parent of the final field, so the
    /// ordinary field initializer path can retain all of its nested aggregate
    /// and scalar-array handling.
    pub(super) fn parse_struct_field_designator(
        &mut self,
        target_pointer: CExpression,
        struct_name: &str,
        root_fields: &[(&str, &RecordField)],
    ) -> Result<(usize, CExpression, RecordField), CSyntaxError> {
        let mut current_struct_name = struct_name.to_string();
        let mut parent_pointer = target_pointer;
        let mut root_index = None;

        loop {
            self.expect(Token::Dot)?;
            let field_name = self.expect_ident("struct field designator")?;
            let layout = self.structs.get(&current_struct_name).ok_or_else(|| {
                self.error_here(format!(
                    "unknown struct declaration `{current_struct_name}`"
                ))
            })?;
            let field = layout.fields.get(&field_name).cloned().ok_or_else(|| {
                self.error_here(format!(
                    "struct `{current_struct_name}` has no field `{field_name}`"
                ))
            })?;

            if root_index.is_none() {
                root_index = root_fields
                    .iter()
                    .position(|(_, candidate)| candidate.offset_bytes() == field.offset_bytes());
            }

            if self.peek() == Some(&Token::LBracket) {
                return Err(
                    self.error_here("array designators in struct initializers are not supported")
                );
            }
            if self.peek() == Some(&Token::Dot) {
                if field.array_element_width().is_some()
                    || !matches!(field.interface_type, InterfaceType::Struct(_))
                    || field.interface_type.base_type().struct_name().is_none()
                {
                    return Err(self
                        .error_here("nested field designators require an embedded struct field"));
                }
                parent_pointer = offset_field_pointer(parent_pointer, field.offset_bytes());
                current_struct_name = field
                    .interface_type
                    .struct_name()
                    .expect("embedded struct designator has a struct name")
                    .to_owned();
                continue;
            }

            self.expect(Token::Equal)?;
            let root_index = root_index.expect("root field designator belongs to the root layout");
            return Ok((root_index, parent_pointer, field));
        }
    }

    pub(super) fn parse_struct_initializer_field(
        &mut self,
        target_pointer: CExpression,
        field: &RecordField,
    ) -> Result<Vec<CStatement>, CSyntaxError> {
        let field_pointer = offset_field_pointer(target_pointer, field.offset_bytes());
        match self.initializer_shape(field)? {
            FieldShape::StructArray(struct_name, dimensions, element_width) => {
                return self.parse_embedded_struct_array_initializer_level(
                    field_pointer,
                    struct_name,
                    &dimensions,
                    0,
                    0,
                    element_width,
                    true,
                );
            }
            FieldShape::Struct(struct_name) => {
                return self.parse_struct_initializer_level(field_pointer, struct_name);
            }
            FieldShape::ScalarArray(element_type, dimensions) => {
                let values =
                    self.parse_scalar_array_field("struct field", &dimensions, element_type)?;
                return Ok(values
                    .map(|(offset, value)| {
                        field_store(
                            offset_field_pointer(field_pointer.clone(), offset),
                            element_type,
                            false,
                            value,
                        )
                    })
                    .collect());
            }
            FieldShape::Scalar => {}
        }
        let mut value = self.parse_expression()?;
        self.reject_discarded_qualifier(
            field.interface_type,
            field.pointee_constant,
            false,
            &mut value,
        )?;
        Ok(vec![field_store(
            field_pointer,
            field.interface_type,
            field.pointee_constant,
            value,
        )])
    }

    /// The stores of one brace level of a struct array's initializer: the
    /// elements it lists, and, when `zero_omitted`, the zero stores of every
    /// element it leaves out. A caller whose declaration zero-fills the array
    /// passes `false`, so an omitted element costs nothing.
    pub(super) fn parse_embedded_struct_array_initializer_level(
        &mut self,
        target_pointer: CExpression,
        struct_name: &str,
        dimensions: &[u32],
        depth: usize,
        flat_prefix: u32,
        element_width: u32,
        zero_omitted: bool,
    ) -> Result<Vec<CStatement>, CSyntaxError> {
        let child_count = dimensions[depth];
        self.expect(Token::LBrace)?;
        let mut stores = Vec::new();
        let mut next_child_index = 0u32;
        let mut initialized_children = BTreeSet::new();
        if self.peek() != Some(&Token::RBrace) {
            loop {
                let child_index = if self.peek() == Some(&Token::LBracket) {
                    self.position += 1;
                    let index =
                        self.parse_local_struct_array_designator(struct_name, depth, child_count)?;
                    self.expect(Token::Equal)?;
                    index
                } else {
                    next_child_index
                };
                next_child_index = child_index
                    .checked_add(1)
                    .expect("validated local struct array initializer index");
                if child_index >= child_count {
                    return Err(
                        self.error_here("too many initializers for an embedded struct array")
                    );
                }
                if zero_omitted {
                    initialized_children.insert(child_index);
                }
                let flat_index = flat_prefix
                    .checked_mul(child_count)
                    .and_then(|index| index.checked_add(child_index))
                    .expect("validated embedded struct array initializer index");
                if depth + 1 == dimensions.len() {
                    if self.peek() != Some(&Token::LBrace) {
                        return Err(self.error_here(
                            "embedded struct array elements require nested `{...}` groups",
                        ));
                    }
                    stores.extend(
                        self.parse_struct_initializer_level(
                            offset_field_pointer(
                                target_pointer.clone(),
                                flat_index
                                    .checked_mul(element_width)
                                    .expect("validated embedded struct array initializer offset"),
                            ),
                            struct_name,
                        )?,
                    );
                } else {
                    if self.peek() != Some(&Token::LBrace) {
                        return Err(self.error_here(
                            "nested embedded struct array initializers require `{...}` groups",
                        ));
                    }
                    stores.extend(self.parse_embedded_struct_array_initializer_level(
                        target_pointer.clone(),
                        struct_name,
                        dimensions,
                        depth + 1,
                        flat_index,
                        element_width,
                        zero_omitted,
                    )?);
                }
                if !self.more_braced_items(format_args!("embedded struct array initializer"))? {
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;

        if zero_omitted {
            self.zero_embedded_struct_array_initializer_level(
                &target_pointer,
                struct_name,
                &dimensions[depth..],
                flat_prefix,
                element_width,
                &initialized_children,
                &mut stores,
            )?;
        }
        Ok(stores)
    }

    pub(super) fn parse_local_struct_array_designator(
        &mut self,
        struct_name: &str,
        depth: usize,
        length: u32,
    ) -> Result<u32, CSyntaxError> {
        let index = self.parse_literal_designator_index("local struct array")?;
        if index >= length {
            return Err(self.error_here(format!(
                "local struct array designator index `{index}` is out of bounds for `struct {struct_name}` dimension {depth} of length {length}"
            )));
        }
        Ok(index)
    }

    pub(super) fn zero_struct_initializer_level(
        &self,
        target_pointer: CExpression,
        struct_name: &str,
    ) -> Result<Vec<CStatement>, CSyntaxError> {
        self.structs
            .get(struct_name)
            .expect("validated struct initializer has a layout")
            .fields_in_order()
            .into_iter()
            .try_fold(Vec::new(), |mut stores, (_, field)| {
                stores.extend(self.zero_struct_initializer_field(target_pointer.clone(), field)?);
                Ok(stores)
            })
    }

    pub(super) fn zero_struct_initializer_field(
        &self,
        target_pointer: CExpression,
        field: &RecordField,
    ) -> Result<Vec<CStatement>, CSyntaxError> {
        let field_pointer = offset_field_pointer(target_pointer, field.offset_bytes());
        match field_shape(field) {
            FieldShape::StructArray(struct_name, dimensions, element_width) => {
                let mut stores = Vec::new();
                self.zero_embedded_struct_array_initializer_level(
                    &field_pointer,
                    struct_name,
                    &dimensions,
                    0,
                    element_width,
                    &BTreeSet::new(),
                    &mut stores,
                )?;
                return Ok(stores);
            }
            FieldShape::Struct(struct_name) => {
                return self.zero_struct_initializer_level(field_pointer, struct_name);
            }
            FieldShape::ScalarArray(element_type, dimensions) => {
                let element_count = dimensions.iter().product::<u32>();
                return Ok((0..element_count)
                    .map(|index| {
                        field_store(
                            offset_field_pointer(
                                field_pointer.clone(),
                                field_element_offset(index, element_type.abi_size_bytes()),
                            ),
                            element_type,
                            false,
                            zero_initializer_value(element_type),
                        )
                    })
                    .collect());
            }
            FieldShape::Scalar => {}
        }
        if matches!(field.interface_type, InterfaceType::Union(_)) {
            return Err(self.error_here(
                "a struct with a union member cannot be zero-initialized in this slice",
            ));
        }
        Ok(vec![field_store(
            field_pointer,
            field.interface_type,
            field.pointee_constant,
            zero_initializer_value(field.interface_type),
        )])
    }

    fn zero_embedded_struct_array_initializer_level(
        &self,
        target_pointer: &CExpression,
        struct_name: &str,
        dimensions: &[u32],
        flat_prefix: u32,
        element_width: u32,
        initialized_children: &BTreeSet<u32>,
        stores: &mut Vec<CStatement>,
    ) -> Result<(), CSyntaxError> {
        // Each omitted child covers a contiguous run of row-major elements.
        let width = array_shape_element_count(&dimensions[1..]).expect("validated child width");
        for child in 0..dimensions[0] {
            if initialized_children.contains(&child) {
                continue;
            }
            let start = flat_prefix
                .checked_mul(dimensions[0])
                .and_then(|base| base.checked_add(child))
                .and_then(|index| index.checked_mul(width))
                .expect("validated embedded struct array initializer index");
            for index in start..start + width {
                let pointer = offset_field_pointer(
                    target_pointer.clone(),
                    field_element_offset(index, element_width),
                );
                stores.extend(self.zero_struct_initializer_level(pointer, struct_name)?);
            }
        }
        Ok(())
    }
}

/// The initializers of one brace level, by the element or field each one
/// initializes. A later initializer for the same subobject overrides the
/// earlier one completely (C11 6.7.9p19), so what only the earlier one wrote
/// is zero. The rest stay in source order.
struct SubobjectInitializers<Key> {
    groups: Vec<Vec<CAggregateInitializer>>,
    latest: BTreeMap<Key, usize>,
}

impl<Key> Default for SubobjectInitializers<Key> {
    fn default() -> Self {
        Self {
            groups: Vec::new(),
            latest: BTreeMap::new(),
        }
    }
}

impl<Key: Ord> SubobjectInitializers<Key> {
    fn set(&mut self, subobject: Key, stores: Vec<CAggregateInitializer>) {
        if let Some(earlier) = self.latest.insert(subobject, self.groups.len()) {
            self.groups[earlier].clear();
        }
        self.groups.push(stores);
    }

    fn into_stores(self) -> Vec<CAggregateInitializer> {
        self.groups.into_iter().flatten().collect()
    }
}

fn field_element_offset(index: u32, width: u32) -> u32 {
    index
        .checked_mul(width)
        .expect("validated struct array initializer offset")
}

fn field_store(
    pointer: CExpression,
    ty: InterfaceType,
    pointee_constant: bool,
    value: CExpression,
) -> CStatement {
    CStatement::Store {
        pointer,
        value,
        value_type: Some(ty),
        lvalue_class: None,
        volatile: false,
        pointee_constant,
        site: CSite::NONE,
    }
}

fn dense_array_values(
    written: Vec<(u32, CExpression)>,
    length: u32,
    zero: CExpression,
) -> Vec<CExpression> {
    let mut values = Vec::with_capacity(length as usize);
    for (index, value) in written {
        values.resize(index as usize, zero.clone());
        values.push(value);
    }
    values.resize(length as usize, zero);
    values
}

/// The initializer values an initializer list's stores write.
pub(super) fn stored_values(stores: &[CStatement]) -> impl Iterator<Item = &CExpression> {
    stores.iter().filter_map(|store| match store {
        CStatement::Store { value, .. } => Some(value),
        _ => None,
    })
}
