//! The C operation a [`super::SyntaxTerm::CUnary`] applies to its operand.
//!
//! A `CUnary` stores its operand as Surface syntax and the operation as a
//! [`CUnaryOp`], which holds everything the C expression holds except the
//! operand. Its C form is the operation applied to the operand's C form,
//! when the operand has one; nothing derived from the operand is stored, so
//! an operand with no C form, such as a pure function's value, needs no
//! placeholder.

use crate::kernel::{ExpressionLoadSource, LayoutOffset, ProgramExpression, ProgramType};

/// Everything `ProgramExpression::Cast` holds except its operand. See that
/// variant's fields for each one's meaning.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct CastShape {
    pub target_type: ProgramType,
    pub integer_mode: crate::kernel::IntegerCastMode,
    pub pointee_struct_size: Option<u32>,
    pub pointee_volatile: bool,
    pub pointee_constant: bool,
    pub explicit_qualification: bool,
}

/// Everything `ProgramExpression::TypedLoad` holds except its pointer. See
/// that variant's fields for each one's meaning.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct TypedLoadShape {
    pub value_type: ProgramType,
    pub volatile: bool,
    pub pointee_constant: bool,
    pub access_class: Option<crate::kernel::effective_type::CAccessClass>,
    pub source: ExpressionLoadSource,
}

/// The member an address-of selects: `&p->f` narrows the field pointer to
/// the field's own `width` bytes (`design/pointer-subobject-bounds.md`).
/// `depth` is how many narrowings the addressed load's pointer carries with
/// that selection; an operand whose pointer carries fewer gets this one.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct MemberSelection {
    pub width: u32,
    pub depth: usize,
}

/// A unary C operation without its operand.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum CUnaryOp {
    Cast(CastShape),
    TypedLoad(TypedLoadShape),
    PointerOffsetBytes(LayoutOffset),
    Subobject {
        width: u32,
        /// An addressed record member has its own nominal pointer type.
        /// A bare kernel bounds selection keeps its operand's type.
        record: Option<ProgramType>,
    },
    AddressOf {
        member: Option<MemberSelection>,
    },
    CheckedObjectAddress(crate::kernel::ObjectExtent),
    Load,
    /// The address of the function `key` names. The operand is only how the
    /// source spelled the name; the address does not depend on it.
    /// `signature` is the function's declared type, which the program's own
    /// `&f` takes wherever a typed pointer receives it;
    /// [`CallbackSignature::UNSPECIFIED`](crate::kernel::CallbackSignature::UNSPECIFIED)
    /// where the front end gives none.
    FunctionAddress {
        key: String,
        signature: crate::kernel::CallbackSignature,
    },
}

impl CastShape {
    /// A cast to `target_type` under `integer_mode`, with no pointee struct
    /// or qualifiers.
    pub fn new(target_type: ProgramType, integer_mode: crate::kernel::IntegerCastMode) -> Self {
        Self {
            target_type,
            integer_mode,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        }
    }
}

/// How many member narrowings are stacked at the top of a pointer.
pub(crate) fn subobject_depth(mut pointer: &ProgramExpression) -> usize {
    let mut depth = 0;
    while let ProgramExpression::Subobject { pointer: inner, .. } = pointer {
        depth += 1;
        pointer = inner;
    }
    depth
}

impl CUnaryOp {
    /// Address a typed load, retaining any existing narrowing unless the
    /// contract selects one more member of the given width.
    pub(super) fn address_of_load(pointer: &ProgramExpression, width: u32) -> Self {
        let member = if width != 0 {
            Some(MemberSelection {
                width,
                depth: subobject_depth(pointer) + 1,
            })
        } else if let ProgramExpression::Subobject { width, .. } = pointer {
            Some(MemberSelection {
                width: *width,
                depth: subobject_depth(pointer),
            })
        } else {
            None
        };
        Self::AddressOf { member }
    }

    /// The operation `expression` applies, and its operand, when it is a
    /// unary C operation.
    pub fn split(expression: &ProgramExpression) -> Option<(Self, &ProgramExpression)> {
        Some(match expression {
            ProgramExpression::Cast {
                expression,
                target_type,
                integer_mode,
                pointee_struct_size,
                pointee_volatile,
                pointee_constant,
                explicit_qualification,
            } => (
                Self::Cast(CastShape {
                    target_type: *target_type,
                    integer_mode: *integer_mode,
                    pointee_struct_size: *pointee_struct_size,
                    pointee_volatile: *pointee_volatile,
                    pointee_constant: *pointee_constant,
                    explicit_qualification: *explicit_qualification,
                }),
                expression,
            ),
            ProgramExpression::TypedLoad {
                pointer,
                value_type,
                volatile,
                pointee_constant,
                access_class,
                source,
            } => (
                Self::TypedLoad(TypedLoadShape {
                    value_type: *value_type,
                    volatile: *volatile,
                    pointee_constant: *pointee_constant,
                    access_class: access_class.clone(),
                    source: source.clone(),
                }),
                pointer,
            ),
            ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
                (Self::PointerOffsetBytes(*bytes), pointer)
            }
            ProgramExpression::Subobject { pointer, width } => (
                Self::Subobject {
                    width: *width,
                    record: None,
                },
                pointer,
            ),
            ProgramExpression::AddressOf(operand) => {
                let op = match operand.as_ref() {
                    ProgramExpression::TypedLoad { pointer, .. } => {
                        Self::address_of_load(pointer, 0)
                    }
                    _ => Self::AddressOf { member: None },
                };
                (op, operand)
            }
            ProgramExpression::CheckedObjectAddress(extent, operand) => {
                (Self::CheckedObjectAddress(*extent), operand)
            }
            ProgramExpression::Load(operand) => (Self::Load, operand),
            _ => return None,
        })
    }

    /// This operation applied to the C expression `operand`.
    pub fn apply(&self, operand: ProgramExpression) -> ProgramExpression {
        let operand = Box::new(operand);
        match self {
            Self::Cast(shape) => ProgramExpression::Cast {
                expression: operand,
                target_type: shape.target_type,
                integer_mode: shape.integer_mode,
                pointee_struct_size: shape.pointee_struct_size,
                pointee_volatile: shape.pointee_volatile,
                pointee_constant: shape.pointee_constant,
                explicit_qualification: shape.explicit_qualification,
            },
            Self::TypedLoad(shape) => ProgramExpression::TypedLoad {
                pointer: operand,
                value_type: shape.value_type,
                volatile: shape.volatile,
                pointee_constant: shape.pointee_constant,
                access_class: shape.access_class.clone(),
                source: shape.source.clone(),
            },
            Self::PointerOffsetBytes(bytes) => ProgramExpression::PointerOffsetBytes {
                pointer: operand,
                bytes: *bytes,
            },
            Self::Subobject { width, record } => {
                let address = ProgramExpression::Subobject {
                    pointer: operand,
                    width: *width,
                };
                match record {
                    Some(ty) => Self::Cast(CastShape::new(
                        ty.ptr(),
                        crate::kernel::IntegerCastMode::PointerCoercion,
                    ))
                    .apply(address),
                    None => address,
                }
            }
            Self::AddressOf { member } => {
                let mut operand = operand;
                // A member address selects the field's own bounds. An operand
                // whose load is narrowed less deeply than the addressed member
                // gets that selection around its pointer, as the parser's field
                // pointer has it; the selection stacks on any narrowing the
                // operand already carries.
                if let Some(member) = member
                    && let ProgramExpression::TypedLoad { pointer, .. } = operand.as_mut()
                    && member.depth > subobject_depth(pointer)
                {
                    // The literal only holds the slot while the pointer moves
                    // into its narrowing; the result never contains it.
                    let inner = std::mem::replace(
                        pointer.as_mut(),
                        crate::kernel::program_expression::int32_literal(0),
                    );
                    **pointer = ProgramExpression::Subobject {
                        pointer: Box::new(inner),
                        width: member.width,
                    };
                }
                ProgramExpression::AddressOf(operand)
            }
            Self::CheckedObjectAddress(extent) => {
                ProgramExpression::CheckedObjectAddress(*extent, operand)
            }
            Self::Load => ProgramExpression::Load(operand),
            Self::FunctionAddress { key, signature } => function_address(key, *signature),
        }
    }

    /// Whether the parser builds this operation over an operand with no C
    /// form, such as a recorded `region(N).result` or a pure function's
    /// value: a cast, a typed load or `byte_offset`. Rewriting another
    /// operation's operand to one with no C form leaves it as it was.
    pub fn accepts_operand_without_c_form(&self) -> bool {
        matches!(
            self,
            Self::Cast(_) | Self::TypedLoad(_) | Self::PointerOffsetBytes(_)
        )
    }

    /// The cast this operation is, when it is one.
    pub fn cast(&self) -> Option<&CastShape> {
        match self {
            Self::Cast(shape) => Some(shape),
            _ => None,
        }
    }

    /// The typed load this operation is, when it is one.
    pub fn typed_load(&self) -> Option<&TypedLoadShape> {
        match self {
            Self::TypedLoad(shape) => Some(shape),
            _ => None,
        }
    }
}

/// The address of the function `key`, at its declared `signature`: the kernel's
/// direct function address, converted by the cast that retags it as a typed
/// store does.
pub(crate) fn function_address(
    key: &str,
    signature: crate::kernel::CallbackSignature,
) -> ProgramExpression {
    let address = ProgramExpression::FunctionAddress(key.to_string());
    if signature == crate::kernel::CallbackSignature::UNSPECIFIED {
        address
    } else {
        crate::kernel::program_expression::cast(
            address,
            crate::kernel::ProgramType::Function(signature).ptr(),
        )
    }
}
