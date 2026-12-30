//! Source-bundle utilities for the C frontend.
//!
//! This is deliberately a small source expander, not a general C preprocessor.
//! It expands supplied project-local headers, object-like replacement macros,
//! a bounded function-like macro subset, a bounded
//! conditional-compilation subset, and rejects all other preprocessor
//! directives so the C parser never silently verifies a different program.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Component, Path};
use std::sync::Arc;

use super::standard_macros::{standard_macro_origin, standard_values};
use crate::source::{SourceOrigin, SourcePosition};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CSourceErrorKind {
    Syntax,
    Unsupported,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CSourceError {
    path: String,
    line: usize,
    message: String,
    pub kind: CSourceErrorKind,
}

impl CSourceError {
    fn new(path: &str, line: usize, message: impl Into<String>) -> Self {
        Self {
            path: path.to_string(),
            line,
            message: message.into(),
            kind: CSourceErrorKind::Syntax,
        }
    }

    fn unsupported(path: &str, line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CSourceErrorKind::Unsupported,
            ..Self::new(path, line, message)
        }
    }
}

impl fmt::Display for CSourceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}:{}: {}", self.path, self.line, self.message)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpandedCSource {
    source: String,
    dependencies: BTreeSet<String>,
    line_map: ExpandedLineMap,
}

impl ExpandedCSource {
    pub fn source(&self) -> &str {
        &self.source
    }

    pub fn dependencies(&self) -> &BTreeSet<String> {
        &self.dependencies
    }

    /// The bundle file and line behind each emitted expanded line.
    pub fn line_map(&self) -> &ExpandedLineMap {
        &self.line_map
    }
}

/// Maps emitted expanded-translation-unit lines to the bundle file and line
/// that produced them, so diagnostics for header-supplied code (such as
/// `static inline` helpers) name the header rather than an expanded offset.
///
/// Like compiler-import locations, the mapping is file-and-line only:
/// macro-expanded columns remain the expanded column.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ExpandedLineMap {
    origins: Vec<Option<Arc<SourceOrigin>>>,
    builtin_concurrency_lines: BTreeSet<usize>,
    /// The line as written, for each emitted line a macro expansion
    /// rewrote, so a diagnostic can quote the expansion site rather than
    /// the replacement text. Keyed by one-based emitted line.
    written_lines: BTreeMap<usize, Arc<str>>,
}

impl ExpandedLineMap {
    pub fn empty() -> Self {
        Self {
            origins: Vec::new(),
            builtin_concurrency_lines: BTreeSet::new(),
            written_lines: BTreeMap::new(),
        }
    }

    fn push(&mut self, origin: Option<Arc<SourceOrigin>>) {
        self.origins.push(origin);
    }

    /// The text each one-based emitted line a macro expansion rewrote had
    /// before expansion.
    pub(crate) fn written_lines(&self) -> &BTreeMap<usize, Arc<str>> {
        &self.written_lines
    }

    pub(crate) fn is_builtin_concurrency_line(&self, line: usize) -> bool {
        self.builtin_concurrency_lines.contains(&line)
    }

    /// The same map with each origin in a source extracted from a larger
    /// file, such as a ```c block of an mdtest, moved to its line in that
    /// file. Other origins are unchanged.
    pub fn in_containers(
        &self,
        containers: &BTreeMap<String, crate::source::SourceContainer>,
    ) -> std::borrow::Cow<'_, Self> {
        if containers.is_empty() {
            return std::borrow::Cow::Borrowed(self);
        }
        let mut relocated = self.clone();
        for origin in relocated.origins.iter_mut().flatten() {
            if let Some(container) = containers.get(origin.filename.as_ref()) {
                *origin = Arc::new(container.origin(origin.line));
            }
        }
        std::borrow::Cow::Owned(relocated)
    }

    /// Maps an expanded-TU position to its bundle origin. Lines with no
    /// origin (removed directives) keep their expanded position.
    pub fn lookup(&self, position: SourcePosition) -> SourcePosition {
        let Some(origin) = self
            .origins
            .get(position.line.saturating_sub(1))
            .and_then(|origin| origin.as_ref())
        else {
            return position;
        };
        SourcePosition::with_origin(
            position.line,
            position.column,
            origin.filename.clone(),
            origin.line,
        )
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum SourceDirective {
    Include(String),
    SystemInclude(String),
    HeaderGuardDefine(String),
    MacroDefinition {
        name: String,
        definition: MacroDefinition,
    },
    MacroUndefine(String),
    ConditionalStart(Conditional),
    ConditionalElif(Conditional),
    ConditionalElse,
    ConditionalEnd,
    PragmaOnce,
    Unsupported(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum MacroDefinition {
    /// Defined for conditionals, with no replacement in ordinary text.
    HeaderGuard,
    ObjectLike(String),
    FunctionLike {
        parameters: Vec<String>,
        replacement: String,
        primitive: Option<KernelMacro>,
    },
}

/// Kernel-header macros whose semantics are modeled directly by the checked
/// C lowering.  Keeping these as source-level operations is important: the
/// GNU replacement text commonly contains statement expressions and helper
/// macros that are outside the source expander's supported subset. Only a
/// definition whose body is one of the recognized forms in
/// [`classify_kernel_macro`] can enable a primitive. A helper alone
/// still expands as an ordinary function-like macro.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum KernelMacro {
    Helper,
    Direct,
    ViaReadHelper,
    ViaWriteHelper,
    ViaWriteOnce,
}

impl MacroDefinition {
    fn object_value(&self) -> Option<&str> {
        match self {
            Self::ObjectLike(value) => Some(value),
            Self::HeaderGuard | Self::FunctionLike { .. } => None,
        }
    }
}

fn target_macros(target: super::target::CTarget) -> BTreeMap<String, MacroDefinition> {
    target
        .predefined_macros()
        .iter()
        .map(|&(name, value)| {
            (
                name.to_string(),
                MacroDefinition::ObjectLike(value.to_string()),
            )
        })
        .collect()
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Conditional {
    Literal(bool),
    ValueLiteral(String),
    Macro(String),
    Ifdef(String),
    Ifndef(String),
    Defined(String),
    Not(Box<Conditional>),
    And(Box<Conditional>, Box<Conditional>),
    Or(Box<Conditional>, Box<Conditional>),
    Comparison {
        left: Box<Conditional>,
        operator: ComparisonOperator,
        right: Box<Conditional>,
    },
    Unsupported(String),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ComparisonOperator {
    Equal,
    NotEqual,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SourceAnalysis {
    directives: BTreeMap<usize, SourceDirective>,
    header_guard_define_line: Option<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ConditionalTruth {
    True,
    False,
    Unknown,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ConditionalFrame {
    parent_active: ConditionalTruth,
    branch_taken: ConditionalTruth,
}

/// Returns the normalized project-local headers directly included by a source.
/// Unsupported system headers and preprocessor directives are rejected. The
/// supported object-like and bounded function-like macro definitions are
/// accepted.
pub fn local_include_paths(source_path: &str, source: &str) -> Result<Vec<String>, CSourceError> {
    local_include_paths_for_target(
        source_path,
        source,
        super::target::CTarget::SUPPORTED,
        &|_| false,
    )
}

/// `is_symlink` says whether a normalized path is a symbolic link.
pub fn local_include_paths_for_target(
    source_path: &str,
    source: &str,
    target: super::target::CTarget,
    is_symlink: &dyn Fn(&str) -> bool,
) -> Result<Vec<String>, CSourceError> {
    let source = splice_source_lines(source);
    let analysis = analyze_source(source_path, &source)?;
    collect_local_include_paths(source_path, &analysis, target, is_symlink)
}

/// Expands all project-local quoted includes reachable from `root_path`.
/// `sources` contains the complete named source bundle, including headers.
pub fn expand_includes<'a>(
    root_path: &str,
    sources: &BTreeMap<&'a str, &'a str>,
) -> Result<ExpandedCSource, CSourceError> {
    expand_includes_for_target(root_path, sources, super::target::CTarget::SUPPORTED)
}

pub fn expand_includes_for_target<'a>(
    root_path: &str,
    sources: &BTreeMap<&'a str, &'a str>,
    target: super::target::CTarget,
) -> Result<ExpandedCSource, CSourceError> {
    let root_source = lookup_source(sources, root_path).ok_or_else(|| {
        CSourceError::new(
            root_path,
            1,
            "root source is not present in the source bundle",
        )
    })?;
    let mut dependencies = BTreeSet::new();
    let mut stack = Vec::new();
    // The path of each `#pragma once` file expanded so far, by its text.
    let mut expanded_once = BTreeMap::new();
    let mut macros = target_macros(target);
    let mut expanded = String::new();
    let mut line_map = ExpandedLineMap::empty();
    let mut origin_names = BTreeMap::new();
    expand_source(
        root_path,
        root_source,
        sources,
        target,
        &mut stack,
        &mut dependencies,
        &mut expanded_once,
        &mut macros,
        None,
        false,
        &mut expanded,
        &mut line_map,
        &mut origin_names,
    )?;
    debug_assert_eq!(
        expanded.chars().filter(|ch| *ch == '\n').count(),
        line_map.origins.len(),
        "expanded text and line map must stay line-aligned"
    );
    Ok(ExpandedCSource {
        source: expanded,
        dependencies,
        line_map,
    })
}

fn origin_for(
    names: &mut BTreeMap<String, Arc<str>>,
    path: &str,
    line: usize,
) -> Arc<SourceOrigin> {
    let filename = names
        .entry(path.to_string())
        .or_insert_with(|| Arc::<str>::from(path))
        .clone();
    Arc::new(SourceOrigin { filename, line })
}

/// Emits a removed-directive placeholder. Placeholders carry no tokens, so
/// they keep no origin; the entry only preserves line-count alignment between
/// the expanded text and the map.
fn push_blank_line(expanded: &mut String, line_map: &mut ExpandedLineMap) {
    expanded.push('\n');
    line_map.push(None);
}

/// The object-like macros of Click's built-in `<limits.h>` for the LP64
/// layout every supported target selects. `CHAR_MIN` and `CHAR_MAX` follow
/// the target's plain `char` and are listed by [`char_limits_macros`].
pub(super) const LIMITS_MACROS: &[(&str, &str)] = &[
    ("CHAR_BIT", "8"),
    ("SCHAR_MIN", "(-128)"),
    ("SCHAR_MAX", "127"),
    ("UCHAR_MAX", "255"),
    ("SHRT_MIN", "(-32768)"),
    ("SHRT_MAX", "32767"),
    ("USHRT_MAX", "65535"),
    ("INT_MIN", "(-2147483647 - 1)"),
    ("INT_MAX", "2147483647"),
    ("UINT_MAX", "4294967295U"),
    ("LONG_MIN", "(-9223372036854775807L - 1)"),
    ("LONG_MAX", "9223372036854775807L"),
    ("ULONG_MAX", "18446744073709551615UL"),
    ("LLONG_MIN", "(-9223372036854775807LL - 1)"),
    ("LLONG_MAX", "9223372036854775807LL"),
    ("ULLONG_MAX", "18446744073709551615ULL"),
];

/// `CHAR_MIN` and `CHAR_MAX` for the target's plain `char`, spelled as the
/// `SCHAR_` or `UCHAR_` values they equal.
pub(super) fn char_limits_macros(
    target: super::target::CTarget,
) -> [(&'static str, &'static str); 2] {
    match target.plain_char() {
        super::target::PlainChar::Unsigned => [("CHAR_MIN", "0"), ("CHAR_MAX", "255")],
        super::target::PlainChar::Signed => [("CHAR_MIN", "(-128)"), ("CHAR_MAX", "127")],
    }
}

/// Defines the built-in `<limits.h>` macros. Including the header again is
/// harmless, but a program's own different definition of one of its names
/// is a conflicting redefinition, as it would be under a C compiler.
fn define_limits_macros(
    source_path: &str,
    line_number: usize,
    target: super::target::CTarget,
    macros: &mut BTreeMap<String, MacroDefinition>,
) -> Result<(), CSourceError> {
    for &(name, value) in LIMITS_MACROS
        .iter()
        .chain(char_limits_macros(target).iter())
    {
        let definition = MacroDefinition::ObjectLike(value.to_string());
        if macros
            .get(name)
            .is_some_and(|existing| existing != &definition)
        {
            return Err(CSourceError::new(
                source_path,
                line_number,
                format!("macro `{name}` is redefined by <limits.h>"),
            ));
        }
        macros.insert(name.to_string(), definition);
    }
    Ok(())
}

fn unsupported_system_header(
    source_path: &str,
    line_number: usize,
    header: &str,
    target: super::target::CTarget,
) -> CSourceError {
    use super::system_headers::{COVERAGE_REFERENCE, modeled_header_names};
    let modeled = modeled_header_names(target)
        .iter()
        .map(|name| format!("<{name}>"))
        .collect::<Vec<_>>()
        .join(", ");
    let elsewhere = super::target::CTarget::ALL
        .iter()
        .find(|other| **other != target && modeled_header_names(**other).contains(&header))
        .map(|other| {
            format!(
                "; Click models it for `{}`, selected with `mode \"{}\";` in the sidecar",
                other.name(),
                other.mode()
            )
        })
        .unwrap_or_default();
    CSourceError::unsupported(
        source_path,
        line_number,
        format!(
            "system header `<{header}>` is not supported for {}{elsewhere}; the modeled headers for {} are {modeled} (see {COVERAGE_REFERENCE})",
            target.name(),
            target.name()
        ),
    )
}

fn expand_source<'a>(
    source_path: &str,
    source: &str,
    sources: &BTreeMap<&'a str, &'a str>,
    target: super::target::CTarget,
    stack: &mut Vec<String>,
    dependencies: &mut BTreeSet<String>,
    expanded_once: &mut BTreeMap<String, String>,
    macros: &mut BTreeMap<String, MacroDefinition>,
    include_site: Option<(&str, usize)>,
    builtin_concurrency: bool,
    expanded: &mut String,
    line_map: &mut ExpandedLineMap,
    origin_names: &mut BTreeMap<String, Arc<str>>,
) -> Result<(), CSourceError> {
    let source = splice_source_lines(source);
    let analysis = analyze_source(source_path, &source)?;
    // Compilers skip a second name of the same file, and GCC a copy of it.
    match expanded_once.get(&source) {
        Some(first) if first == source_path => return Ok(()),
        Some(first) => {
            let (error_path, error_line) = include_site.unwrap_or((source_path, 1));
            return Err(CSourceError::new(
                error_path,
                error_line,
                format!(
                    "`{source_path}` has the same text as `{first}`, whose `#pragma once` may make a compiler skip it; include the header by one name"
                ),
            ));
        }
        None => {}
    }
    if let Some(cycle_start) = stack.iter().position(|path| path == source_path) {
        let mut cycle = stack[cycle_start..].to_vec();
        cycle.push(source_path.to_string());
        let (error_path, error_line) = include_site.unwrap_or((source_path, 1));
        return Err(CSourceError::new(
            error_path,
            error_line,
            format!("include cycle: {}", cycle.join(" -> ")),
        ));
    }
    stack.push(source_path.to_string());
    let mut macro_block_comment = false;
    let mut trailing_name = None;
    let mut conditional_stack = Vec::new();
    let mut active = ConditionalTruth::True;
    for (index, line) in source.lines().enumerate() {
        let line_number = index + 1;
        let Some(directive) = analysis.directives.get(&line_number) else {
            if active != ConditionalTruth::False {
                let expanded_line = expand_macros_in_line(
                    line,
                    macros,
                    &mut macro_block_comment,
                    &mut trailing_name,
                )
                .map_err(|message| CSourceError::new(source_path, line_number, message))?;
                debug_assert!(
                    !expanded_line.contains('\n'),
                    "macro expansion must not introduce new lines"
                );
                expanded.push_str(&expanded_line);
                line_map.push(Some(origin_for(origin_names, source_path, line_number)));
                if expanded_line != line {
                    line_map
                        .written_lines
                        .insert(line_map.origins.len(), Arc::from(line));
                }
                if builtin_concurrency {
                    line_map
                        .builtin_concurrency_lines
                        .insert(line_map.origins.len());
                }
            } else {
                line_map.push(None);
            }
            expanded.push('\n');
            continue;
        };
        if active != ConditionalTruth::False
            && matches!(
                directive,
                SourceDirective::Include(_) | SourceDirective::SystemInclude(_)
            )
            && let Some(invoked) = &trailing_name
        {
            return Err(split_invocation(source_path, line_number, invoked));
        }
        match directive {
            SourceDirective::ConditionalStart(_)
            | SourceDirective::ConditionalElif(_)
            | SourceDirective::ConditionalElse
            | SourceDirective::ConditionalEnd => {
                active = advance_conditional(
                    directive,
                    &mut conditional_stack,
                    active,
                    source_path,
                    line_number,
                    |condition, name| {
                        // Click's own headers ask what Click defines.
                        if source_path.starts_with('<') {
                            Ok(evaluate_condition_for_discovery(condition, macros, false))
                        } else {
                            evaluate_condition(condition, name, macros)
                        }
                    },
                )?;
            }
            _ if active == ConditionalTruth::False => {}
            SourceDirective::Include(include) => {
                let included_path =
                    resolve_include_path(source_path, line_number, include, &|_| false)?;
                let included_source = lookup_source(sources, &included_path).ok_or_else(|| {
                    CSourceError::new(
                        source_path,
                        line_number,
                        format!(
                            "cannot resolve local include `{}` as {included_path} in the source bundle",
                            include
                        ),
                    )
                })?;
                dependencies.insert(included_path.clone());
                expand_source(
                    &included_path,
                    included_source,
                    sources,
                    target,
                    stack,
                    dependencies,
                    expanded_once,
                    macros,
                    Some((source_path, line_number)),
                    false,
                    expanded,
                    line_map,
                    origin_names,
                )?;
                continue;
            }
            SourceDirective::SystemInclude(header) => {
                if !source_path.starts_with('<') {
                    let first = macros
                        .insert(included_marker(header), MacroDefinition::HeaderGuard)
                        .is_none();
                    if first {
                        for (name, value) in standard_values(header) {
                            macros.insert(name.into(), MacroDefinition::ObjectLike(value.into()));
                        }
                    }
                }
                let modeled = match (target, header.as_str()) {
                    (_, "stdint.h" | "inttypes.h" | "stdbool.h") => None,
                    (super::target::CTarget::X86_64LinuxUserspace, "stddef.h") => {
                        macros.insert(
                            "NULL".into(),
                            MacroDefinition::ObjectLike("((void*)0)".into()),
                        );
                        None
                    }
                    (_, "limits.h") => {
                        define_limits_macros(source_path, line_number, target, macros)?;
                        None
                    }
                    (
                        super::target::CTarget::X86_64LinuxUserspace,
                        "assert.h" | "errno.h" | "locale.h" | "math.h" | "string.h" | "strings.h"
                        | "stdlib.h" | "stdio.h" | "stdarg.h" | "sys/types.h" | "unistd.h",
                    ) => Some((super::system_headers::declaration_header(header), false)),
                    (super::target::CTarget::X86_64LinuxUserspace, "stdatomic.h") => {
                        Some((include_str!("modeled_stdatomic.h"), true))
                    }
                    (super::target::CTarget::X86_64LinuxUserspace, "pthread.h") => {
                        Some((include_str!("modeled_pthread.h"), true))
                    }
                    _ => {
                        return Err(unsupported_system_header(
                            source_path,
                            line_number,
                            header,
                            target,
                        ));
                    }
                };
                if let Some((text, builtin_concurrency)) = modeled {
                    expand_source(
                        &format!("<{header}>"),
                        text,
                        sources,
                        target,
                        stack,
                        dependencies,
                        expanded_once,
                        macros,
                        Some((source_path, line_number)),
                        builtin_concurrency,
                        expanded,
                        line_map,
                        origin_names,
                    )?;
                }
            }
            SourceDirective::MacroDefinition { name, definition } => {
                if macros.insert(name.clone(), definition.clone()).is_some() {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        format!("macro `{name}` is redefined"),
                    ));
                }
            }
            SourceDirective::MacroUndefine(name) => {
                macros.remove(name);
            }
            SourceDirective::HeaderGuardDefine(name) => {
                if analysis.header_guard_define_line != Some(line_number) {
                    return Err(CSourceError::unsupported(
                        source_path,
                        line_number,
                        "only whole-header guards are supported; valueless `#define` is not supported here",
                    ));
                }
                if macros
                    .insert(name.clone(), MacroDefinition::HeaderGuard)
                    .is_some()
                {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        format!("macro `{name}` is redefined"),
                    ));
                }
            }
            SourceDirective::PragmaOnce => {
                expanded_once.insert(source.to_string(), source_path.to_string());
            }
            SourceDirective::Unsupported(message) => {
                return Err(CSourceError::unsupported(source_path, line_number, message));
            }
        }
        // Local includes replace their line. Other directives leave a blank line.
        push_blank_line(expanded, line_map);
    }
    debug_assert!(conditional_stack.is_empty());
    if include_site.is_some()
        && let Some(invoked) = &trailing_name
    {
        let end = source.lines().count();
        return Err(split_invocation(source_path, end, invoked));
    }
    stack.pop();
    Ok(())
}

/// The name of a function-like macro ends a file's text, so an invocation
/// could continue in another file.
fn split_invocation(source_path: &str, line: usize, invoked: &str) -> CSourceError {
    CSourceError::unsupported(
        source_path,
        line,
        format!("an invocation of function-like macro `{invoked}` across files is not supported"),
    )
}

fn collect_local_include_paths(
    source_path: &str,
    analysis: &SourceAnalysis,
    target: super::target::CTarget,
    is_symlink: &dyn Fn(&str) -> bool,
) -> Result<Vec<String>, CSourceError> {
    let mut includes = Vec::new();
    let mut macros = target_macros(target);
    let mut conditional_stack = Vec::new();
    let mut active = ConditionalTruth::True;
    let mut may_have_external_macros = false;
    for (&line_number, directive) in &analysis.directives {
        match directive {
            SourceDirective::ConditionalStart(_)
            | SourceDirective::ConditionalElif(_)
            | SourceDirective::ConditionalElse
            | SourceDirective::ConditionalEnd => {
                active = advance_conditional(
                    directive,
                    &mut conditional_stack,
                    active,
                    source_path,
                    line_number,
                    |condition, _| {
                        Ok(evaluate_condition_for_discovery(
                            condition,
                            &macros,
                            may_have_external_macros,
                        ))
                    },
                )?;
            }
            SourceDirective::Include(include) if active != ConditionalTruth::False => {
                if active == ConditionalTruth::True {
                    may_have_external_macros = true;
                }
                includes.push(resolve_include_path(
                    source_path,
                    line_number,
                    include,
                    is_symlink,
                )?);
            }
            SourceDirective::Include(_) => {}
            SourceDirective::SystemInclude(header) if active != ConditionalTruth::False => {
                match (target, header.as_str()) {
                    (_, "stdint.h" | "inttypes.h" | "stdbool.h") => {}
                    (super::target::CTarget::X86_64LinuxUserspace, "stddef.h") => {
                        macros.insert(
                            "NULL".into(),
                            MacroDefinition::ObjectLike("((void*)0)".into()),
                        );
                    }
                    (_, "limits.h") => {
                        define_limits_macros(source_path, line_number, target, &mut macros)?;
                    }
                    (super::target::CTarget::X86_64LinuxUserspace, "string.h" | "stdlib.h") => {
                        if !macros.contains_key("NULL") {
                            macros.insert(
                                "NULL".into(),
                                MacroDefinition::ObjectLike("((void*)0)".into()),
                            );
                        }
                    }
                    (
                        super::target::CTarget::X86_64LinuxUserspace,
                        "assert.h" | "errno.h" | "locale.h" | "math.h" | "unistd.h",
                    ) => {
                        if active == ConditionalTruth::True && !may_have_external_macros {
                            // Discover the same macro definitions that the source expander uses.
                            expand_source(
                                &format!("<{header}>"),
                                super::system_headers::declaration_header(header),
                                &BTreeMap::new(),
                                target,
                                &mut Vec::new(),
                                &mut BTreeSet::new(),
                                &mut BTreeMap::new(),
                                &mut macros,
                                Some((source_path, line_number)),
                                false,
                                &mut String::new(),
                                &mut ExpandedLineMap::default(),
                                &mut BTreeMap::new(),
                            )?;
                        } else {
                            may_have_external_macros = true;
                        }
                    }
                    (
                        super::target::CTarget::X86_64LinuxUserspace,
                        "pthread.h" | "stdatomic.h" | "stdarg.h" | "stdio.h" | "sys/types.h",
                    ) => {}
                    _ => {
                        return Err(unsupported_system_header(
                            source_path,
                            line_number,
                            header,
                            target,
                        ));
                    }
                }
            }
            SourceDirective::SystemInclude(_) => {}
            SourceDirective::MacroDefinition { name, definition }
                if active == ConditionalTruth::True =>
            {
                if macros.insert(name.clone(), definition.clone()).is_some() {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        format!("macro `{name}` is redefined"),
                    ));
                }
            }
            SourceDirective::MacroDefinition { .. } => {}
            SourceDirective::MacroUndefine(name) if active != ConditionalTruth::False => {
                macros.remove(name);
            }
            SourceDirective::MacroUndefine(_) => {}
            SourceDirective::HeaderGuardDefine(name) if active == ConditionalTruth::True => {
                if analysis.header_guard_define_line != Some(line_number) {
                    return Err(CSourceError::unsupported(
                        source_path,
                        line_number,
                        "only whole-header guards are supported; valueless `#define` is not supported here",
                    ));
                }
                macros
                    .entry(name.clone())
                    .or_insert(MacroDefinition::HeaderGuard);
            }
            SourceDirective::HeaderGuardDefine(_) => {}
            SourceDirective::PragmaOnce => {}
            SourceDirective::Unsupported(message) if active != ConditionalTruth::False => {
                return Err(CSourceError::unsupported(source_path, line_number, message));
            }
            SourceDirective::Unsupported(_) => {}
        }
    }
    debug_assert!(conditional_stack.is_empty());
    Ok(includes)
}

// Structure is validated before either pass. Only evaluate reachable branches,
// including branches whose activity is still unknown during include discovery.
fn advance_conditional(
    directive: &SourceDirective,
    stack: &mut Vec<ConditionalFrame>,
    active: ConditionalTruth,
    path: &str,
    line: usize,
    evaluate: impl FnOnce(&Conditional, &str) -> Result<ConditionalTruth, String>,
) -> Result<ConditionalTruth, CSourceError> {
    let test = |condition: &Conditional, name: &str| {
        if let Conditional::Unsupported(expression) = condition {
            return Err(CSourceError::unsupported(
                path,
                line,
                unsupported_condition_message(expression),
            ));
        }
        evaluate(condition, name).map_err(|message| CSourceError::new(path, line, message))
    };
    Ok(match directive {
        SourceDirective::ConditionalStart(condition) => {
            let taken = if active == ConditionalTruth::False {
                ConditionalTruth::False
            } else {
                test(condition, "if")?
            };
            stack.push(ConditionalFrame {
                parent_active: active,
                branch_taken: taken,
            });
            and_truth(active, taken)
        }
        SourceDirective::ConditionalElif(condition) => {
            let frame = stack.last_mut().expect("validated #elif");
            let available = and_truth(frame.parent_active, negate_truth(frame.branch_taken));
            if available == ConditionalTruth::False {
                return Ok(ConditionalTruth::False);
            }
            let taken = test(condition, "elif")?;
            frame.branch_taken = or_truth(frame.branch_taken, taken);
            and_truth(available, taken)
        }
        SourceDirective::ConditionalElse => {
            let frame = stack.last().expect("validated #else");
            and_truth(frame.parent_active, negate_truth(frame.branch_taken))
        }
        SourceDirective::ConditionalEnd => stack.pop().expect("validated #endif").parent_active,
        _ => unreachable!("expected a conditional directive"),
    })
}

fn defined_truth(defined: bool, may_have_external_macros: bool) -> ConditionalTruth {
    if defined {
        ConditionalTruth::True
    } else if may_have_external_macros {
        ConditionalTruth::Unknown
    } else {
        ConditionalTruth::False
    }
}

/// Whether `name` is defined here. A standard macro that a compiler defines at
/// this point and Click leaves out is refused: Click cannot say it is
/// undefined without selecting a branch the compiler does not.
fn condition_defines(
    name: &str,
    macros: &BTreeMap<String, MacroDefinition>,
) -> Result<bool, String> {
    if macros.contains_key(name) {
        return Ok(true);
    }
    match standard_macro_origin(name, |header| macros.contains_key(&included_marker(header))) {
        Some(origin) => Err(format!(
            "a conditional cannot test the standard macro `{name}`: {origin}, but Click does not"
        )),
        None => Ok(false),
    }
}

/// The key that records in a macro table that `<header>` has been read. No
/// macro can have this name.
fn included_marker(header: &str) -> String {
    format!("<{header}>")
}

fn evaluate_condition(
    condition: &Conditional,
    directive_name: &str,
    macros: &BTreeMap<String, MacroDefinition>,
) -> Result<ConditionalTruth, String> {
    match condition {
        Conditional::Literal(value) => Ok(if *value {
            ConditionalTruth::True
        } else {
            ConditionalTruth::False
        }),
        Conditional::ValueLiteral(value) => Err(format!(
            "unsupported conditional expression `#{directive_name} {value}`; expected `0` or `1`, or a supported comparison"
        )),
        Conditional::Macro(name) => {
            if !condition_defines(name, macros)? {
                return Ok(ConditionalTruth::False);
            }
            let Some(value) = macros.get(name).and_then(MacroDefinition::object_value) else {
                return Err(format!(
                    "unsupported conditional expression `#{directive_name} {name}`; expected a previously defined literal macro"
                ));
            };
            macro_condition_truth(value).ok_or_else(|| {
                format!(
                    "unsupported conditional expression `#{directive_name} {name}`; expected `{name}` to be defined as 0 or 1"
                )
            })
        }
        Conditional::Ifdef(name) | Conditional::Defined(name) => {
            Ok(defined_truth(condition_defines(name, macros)?, false))
        }
        Conditional::Ifndef(name) => Ok(negate_truth(defined_truth(
            condition_defines(name, macros)?,
            false,
        ))),
        Conditional::Not(condition) => {
            evaluate_condition(condition, directive_name, macros).map(negate_truth)
        }
        Conditional::And(left, right) => {
            let left = evaluate_condition(left, directive_name, macros)?;
            if left == ConditionalTruth::False {
                Ok(ConditionalTruth::False)
            } else {
                let right = evaluate_condition(right, directive_name, macros)?;
                Ok(and_truth(left, right))
            }
        }
        Conditional::Or(left, right) => {
            let left = evaluate_condition(left, directive_name, macros)?;
            if left == ConditionalTruth::True {
                Ok(ConditionalTruth::True)
            } else {
                let right = evaluate_condition(right, directive_name, macros)?;
                Ok(or_truth(left, right))
            }
        }
        Conditional::Comparison {
            left,
            operator,
            right,
        } => {
            let left = evaluate_comparison_operand(left, directive_name, macros)?;
            let right = evaluate_comparison_operand(right, directive_name, macros)?;
            Ok(compare_values(left, *operator, right))
        }
        Conditional::Unsupported(expression) => Err(unsupported_condition_message(expression)),
    }
}

fn unsupported_condition_message(expression: &str) -> String {
    format!(
        "unsupported conditional expression `#{expression}`; expected bounded `#if` atoms combined with `!`, `&&`, `||`, or parentheses"
    )
}

fn evaluate_condition_for_discovery(
    condition: &Conditional,
    macros: &BTreeMap<String, MacroDefinition>,
    may_have_external_macros: bool,
) -> ConditionalTruth {
    let eval = |term: &Conditional| {
        evaluate_condition_for_discovery(term, macros, may_have_external_macros)
    };
    let operand = |term: &Conditional| {
        comparison_operand_for_discovery(term, macros, may_have_external_macros)
    };
    let defined = |name: &str| defined_truth(macros.contains_key(name), may_have_external_macros);
    match condition {
        Conditional::Literal(value) => {
            if *value {
                ConditionalTruth::True
            } else {
                ConditionalTruth::False
            }
        }
        Conditional::ValueLiteral(_) => ConditionalTruth::Unknown,
        Conditional::Macro(name) => {
            if !may_have_external_macros && !macros.contains_key(name) {
                ConditionalTruth::False
            } else {
                macros
                    .get(name)
                    .and_then(MacroDefinition::object_value)
                    .and_then(macro_condition_truth)
                    .unwrap_or(ConditionalTruth::Unknown)
            }
        }
        Conditional::Ifdef(name) | Conditional::Defined(name) => defined(name),
        Conditional::Ifndef(name) => negate_truth(defined(name)),
        Conditional::Not(condition) => negate_truth(eval(condition)),
        Conditional::And(left, right) => match eval(left) {
            ConditionalTruth::False => ConditionalTruth::False,
            left => and_truth(left, eval(right)),
        },
        Conditional::Or(left, right) => match eval(left) {
            ConditionalTruth::True => ConditionalTruth::True,
            left => or_truth(left, eval(right)),
        },
        Conditional::Comparison {
            left,
            operator,
            right,
        } => operand(left)
            .and_then(|left| operand(right).map(|right| compare_values(left, *operator, right)))
            .unwrap_or(ConditionalTruth::Unknown),
        Conditional::Unsupported(_) => ConditionalTruth::Unknown,
    }
}

fn evaluate_comparison_operand(
    condition: &Conditional,
    directive_name: &str,
    macros: &BTreeMap<String, MacroDefinition>,
) -> Result<u64, String> {
    match condition {
        Conditional::Literal(value) => Ok(u64::from(*value)),
        Conditional::ValueLiteral(value) => preprocessor_literal_value(value).ok_or_else(|| {
            format!(
                "unsupported conditional expression `#{directive_name}`; expected integer or character literal operands"
            )
        }),
        Conditional::Macro(name) => {
            if !condition_defines(name, macros)? {
                return Ok(0);
            }
            let Some(value) = macros.get(name).and_then(MacroDefinition::object_value) else {
                return Err(format!(
                    "unsupported conditional expression `#{directive_name}`; expected `{name}` to be a previously defined literal macro"
                ));
            };
            preprocessor_literal_value(value).ok_or_else(|| {
                format!(
                    "unsupported conditional expression `#{directive_name}`; expected `{name}` to be defined as one integer or character literal"
                )
            })
        }
        Conditional::Defined(name) => Ok(u64::from(condition_defines(name, macros)?)),
        _ => Err(format!(
            "unsupported conditional expression `#{directive_name}`; comparison operands must be literal values or macro names"
        )),
    }
}

fn comparison_operand_for_discovery(
    condition: &Conditional,
    macros: &BTreeMap<String, MacroDefinition>,
    may_have_external_macros: bool,
) -> Option<u64> {
    match condition {
        Conditional::Literal(value) => Some(u64::from(*value)),
        Conditional::ValueLiteral(value) => preprocessor_literal_value(value),
        Conditional::Macro(name) => {
            if !may_have_external_macros && !macros.contains_key(name) {
                Some(0)
            } else {
                macros
                    .get(name)
                    .and_then(MacroDefinition::object_value)
                    .and_then(preprocessor_literal_value)
            }
        }
        Conditional::Defined(name) => {
            match defined_truth(macros.contains_key(name), may_have_external_macros) {
                ConditionalTruth::True => Some(1),
                ConditionalTruth::False => Some(0),
                ConditionalTruth::Unknown => None,
            }
        }
        _ => None,
    }
}

fn compare_values(left: u64, operator: ComparisonOperator, right: u64) -> ConditionalTruth {
    let equal = left == right;
    match operator {
        ComparisonOperator::Equal if equal => ConditionalTruth::True,
        ComparisonOperator::Equal => ConditionalTruth::False,
        ComparisonOperator::NotEqual if equal => ConditionalTruth::False,
        ComparisonOperator::NotEqual => ConditionalTruth::True,
    }
}

fn macro_condition_truth(value: &str) -> Option<ConditionalTruth> {
    match value {
        "0" => Some(ConditionalTruth::False),
        "1" => Some(ConditionalTruth::True),
        _ => None,
    }
}

fn and_truth(left: ConditionalTruth, right: ConditionalTruth) -> ConditionalTruth {
    match (left, right) {
        (ConditionalTruth::False, _) | (_, ConditionalTruth::False) => ConditionalTruth::False,
        (ConditionalTruth::True, ConditionalTruth::True) => ConditionalTruth::True,
        _ => ConditionalTruth::Unknown,
    }
}

fn or_truth(left: ConditionalTruth, right: ConditionalTruth) -> ConditionalTruth {
    match (left, right) {
        (ConditionalTruth::True, _) | (_, ConditionalTruth::True) => ConditionalTruth::True,
        (ConditionalTruth::False, ConditionalTruth::False) => ConditionalTruth::False,
        _ => ConditionalTruth::Unknown,
    }
}

fn negate_truth(value: ConditionalTruth) -> ConditionalTruth {
    match value {
        ConditionalTruth::True => ConditionalTruth::False,
        ConditionalTruth::False => ConditionalTruth::True,
        ConditionalTruth::Unknown => ConditionalTruth::Unknown,
    }
}

fn analyze_source(source_path: &str, source: &str) -> Result<SourceAnalysis, CSourceError> {
    let mut directives = BTreeMap::new();
    // Only the first two and final significant lines determine the guard.
    let (mut first, mut second, mut last) = (None, None, None);
    let mut in_comment = false;
    for (index, line) in source.lines().enumerate() {
        // `-std=c11` replaces these before anything else, and GNU modes do not.
        if let Some(trigraph) = line
            .as_bytes()
            .windows(3)
            .find(|bytes| bytes.starts_with(b"??") && b"=/'()!<>-".contains(&bytes[2]))
        {
            return Err(CSourceError::unsupported(
                source_path,
                index + 1,
                format!(
                    "the trigraph `??{}` is not supported",
                    char::from(trigraph[2])
                ),
            ));
        }
        let Some(content) = leading_content(line, &mut in_comment) else {
            continue;
        };
        let number = index + 1;
        in_comment = opens_block_comment(content);
        if let Some(text) = content.strip_prefix('#') {
            let directive = parse_directive(source_path, number, text.trim_start())?;
            let pragma = matches!(directive, SourceDirective::PragmaOnce);
            directives.insert(number, directive);
            if pragma {
                continue;
            }
        }
        if first.is_none() {
            first = Some(number);
        } else if second.is_none() {
            second = Some(number);
        } else {
            last = Some(number);
        }
    }
    validate_conditional_structure(source_path, &directives)?;
    let at = |line: Option<usize>| line.and_then(|n| directives.get(&n));
    let header_guard_define_line = match (at(first), at(second), at(last)) {
        (
            Some(SourceDirective::ConditionalStart(Conditional::Ifndef(start))),
            Some(SourceDirective::HeaderGuardDefine(define)),
            Some(SourceDirective::ConditionalEnd),
        ) if start == define => second,
        _ => None,
    };

    Ok(SourceAnalysis {
        directives,
        header_guard_define_line,
    })
}

fn validate_conditional_structure(
    source_path: &str,
    directives: &BTreeMap<usize, SourceDirective>,
) -> Result<(), CSourceError> {
    let mut stack = Vec::new();
    for (&line_number, directive) in directives {
        match directive {
            SourceDirective::ConditionalStart(_) => stack.push((line_number, false)),
            SourceDirective::ConditionalElif(_) => {
                let Some((_, else_seen)) = stack.last() else {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        "unmatched `#elif`; expected an open conditional",
                    ));
                };
                if *else_seen {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        "`#elif` after `#else` is not supported",
                    ));
                }
            }
            SourceDirective::ConditionalElse => {
                let Some((_, else_seen)) = stack.last_mut() else {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        "unmatched `#else`; expected an open conditional",
                    ));
                };
                if *else_seen {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        "multiple `#else` directives are not supported in one conditional",
                    ));
                }
                *else_seen = true;
            }
            SourceDirective::ConditionalEnd if stack.pop().is_none() => {
                return Err(CSourceError::new(
                    source_path,
                    line_number,
                    "unmatched `#endif`; expected an open conditional",
                ));
            }
            _ => {}
        }
    }
    if let Some((line_number, _)) = stack.last() {
        return Err(CSourceError::new(
            source_path,
            *line_number,
            "unterminated conditional; expected `#endif`",
        ));
    }
    Ok(())
}

fn parse_directive(
    source_path: &str,
    line_number: usize,
    directive: &str,
) -> Result<SourceDirective, CSourceError> {
    let keyword = |word: &str| {
        directive.strip_prefix(word).filter(|rest| {
            rest.chars()
                .next()
                .is_none_or(|ch| !is_identifier_continue(ch))
        })
    };
    if let Some(rest) = keyword("include") {
        let rest = rest.trim_start();
        let Some(rest) = rest.strip_prefix('"') else {
            if rest.starts_with('<') {
                let Some(end) = rest.find('>') else {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        "malformed system include; missing closing `>`",
                    ));
                };
                let header = &rest[1..end];
                if !trailing_comments_only(&rest[end + 1..]) {
                    return Err(CSourceError::new(
                        source_path,
                        line_number,
                        "malformed system include; expected only a header name",
                    ));
                }
                // Whether the target models the header is decided where the
                // include is expanded, so the refusal can name the target.
                return Ok(SourceDirective::SystemInclude(header.to_string()));
            }
            return Err(CSourceError::new(
                source_path,
                line_number,
                "malformed include; expected a quoted project-local header",
            ));
        };
        let Some(end) = rest.find('"') else {
            return Err(CSourceError::new(
                source_path,
                line_number,
                "malformed include; missing closing quote",
            ));
        };
        let include = &rest[..end];
        if include.is_empty() || !trailing_comments_only(&rest[end + 1..]) {
            return Err(CSourceError::new(
                source_path,
                line_number,
                "malformed include; expected only a quoted header path",
            ));
        }
        return Ok(SourceDirective::Include(include.to_string()));
    }
    if let Some(rest) = keyword("ifndef") {
        let (name, trailing) = split_identifier(rest.trim_start());
        if let Some(name) = name.filter(|_| trailing_comments_only(trailing)) {
            return Ok(SourceDirective::ConditionalStart(Conditional::Ifndef(name)));
        }
        return Err(CSourceError::new(
            source_path,
            line_number,
            "malformed header guard; expected `#ifndef NAME`",
        ));
    }
    if let Some(rest) = keyword("ifdef") {
        let (name, trailing) = split_identifier(rest.trim_start());
        if let Some(name) = name.filter(|_| trailing_comments_only(trailing)) {
            return Ok(SourceDirective::ConditionalStart(Conditional::Ifdef(name)));
        }
        return Err(CSourceError::new(
            source_path,
            line_number,
            "malformed conditional; expected `#ifdef NAME`",
        ));
    }
    if let Some(rest) = keyword("if") {
        return Ok(SourceDirective::ConditionalStart(parse_condition(
            "if", rest,
        )));
    }
    if let Some(rest) = keyword("elif") {
        return Ok(SourceDirective::ConditionalElif(parse_condition(
            "elif", rest,
        )));
    }
    if let Some(rest) = keyword("define") {
        let (name, trailing) = split_identifier(rest.trim_start());
        let Some(name) = name else {
            return Ok(SourceDirective::Unsupported(
                "malformed macro definition; expected `#define NAME VALUE`".to_string(),
            ));
        };
        if trailing.starts_with('(') {
            return Ok(match parse_function_macro_definition(&name, trailing) {
                Ok(definition) => SourceDirective::MacroDefinition { name, definition },
                Err(message) => SourceDirective::Unsupported(message.to_string()),
            });
        }
        if trailing_comments_only(trailing) {
            return Ok(SourceDirective::HeaderGuardDefine(name));
        }
        return Ok(match parse_macro_replacement(trailing.trim_start()) {
            Ok(value) => SourceDirective::MacroDefinition {
                name,
                definition: MacroDefinition::ObjectLike(value),
            },
            Err(message) => SourceDirective::Unsupported(message.to_string()),
        });
    }
    if let Some(rest) = keyword("undef") {
        let (name, trailing) = split_identifier(rest.trim_start());
        if let Some(name) = name.filter(|_| trailing_comments_only(trailing)) {
            return Ok(SourceDirective::MacroUndefine(name));
        }
        return Ok(SourceDirective::Unsupported(
            "malformed macro undefinition; expected `#undef NAME`".to_string(),
        ));
    }
    if directive
        .strip_prefix("else")
        .is_some_and(trailing_comments_only)
    {
        return Ok(SourceDirective::ConditionalElse);
    }
    if directive
        .strip_prefix("endif")
        .is_some_and(trailing_comments_only)
    {
        return Ok(SourceDirective::ConditionalEnd);
    }
    if let Some(rest) = directive.strip_prefix("pragma")
        && rest.chars().next().is_some_and(char::is_whitespace)
        && rest
            .trim_start()
            .strip_prefix("once")
            .is_some_and(trailing_comments_only)
    {
        return Ok(SourceDirective::PragmaOnce);
    }
    Ok(SourceDirective::Unsupported(format!(
        "unsupported preprocessor directive `#{directive}`"
    )))
}

fn parse_condition(directive_name: &str, input: &str) -> Conditional {
    let rest = input.trim_start();
    let expression = rest.trim();
    let mut parser = ConditionalParser::new(rest);
    match parser.parse() {
        Ok(condition) if condition_is_supported(&condition) => condition,
        Err(()) => Conditional::Unsupported(format!("{directive_name} {expression}")),
        Ok(_) => Conditional::Unsupported(format!("{directive_name} {expression}")),
    }
}

fn condition_is_supported(condition: &Conditional) -> bool {
    match condition {
        Conditional::Literal(_)
        | Conditional::Macro(_)
        | Conditional::Ifdef(_)
        | Conditional::Ifndef(_)
        | Conditional::Defined(_) => true,
        Conditional::ValueLiteral(_) | Conditional::Unsupported(_) => false,
        Conditional::Not(condition) => condition_is_supported(condition),
        Conditional::And(left, right) | Conditional::Or(left, right) => {
            condition_is_supported(left) && condition_is_supported(right)
        }
        Conditional::Comparison {
            left,
            operator: _,
            right,
        } => comparison_operand_is_supported(left) && comparison_operand_is_supported(right),
    }
}

fn comparison_operand_is_supported(condition: &Conditional) -> bool {
    matches!(
        condition,
        Conditional::Literal(_)
            | Conditional::ValueLiteral(_)
            | Conditional::Macro(_)
            | Conditional::Defined(_)
    )
}

struct ConditionalParser<'a> {
    input: &'a str,
    position: usize,
}

impl<'a> ConditionalParser<'a> {
    fn new(input: &'a str) -> Self {
        Self { input, position: 0 }
    }

    fn parse(&mut self) -> Result<Conditional, ()> {
        let condition = self.parse_or()?;
        self.skip_trivia();
        trailing_comments_only(&self.input[self.position..])
            .then_some(condition)
            .ok_or(())
    }

    fn parse_or(&mut self) -> Result<Conditional, ()> {
        let mut condition = self.parse_and()?;
        loop {
            self.skip_trivia();
            if !self.consume("||") {
                return Ok(condition);
            }
            let right = self.parse_and()?;
            condition = Conditional::Or(Box::new(condition), Box::new(right));
        }
    }

    fn parse_and(&mut self) -> Result<Conditional, ()> {
        let mut condition = self.parse_comparison()?;
        loop {
            self.skip_trivia();
            if !self.consume("&&") {
                return Ok(condition);
            }
            let right = self.parse_comparison()?;
            condition = Conditional::And(Box::new(condition), Box::new(right));
        }
    }

    fn parse_comparison(&mut self) -> Result<Conditional, ()> {
        let left = self.parse_unary()?;
        self.skip_trivia();
        let operator = if self.consume("==") {
            ComparisonOperator::Equal
        } else if self.consume("!=") {
            ComparisonOperator::NotEqual
        } else {
            return Ok(left);
        };
        let right = self.parse_unary()?;
        if !comparison_operand_is_supported(&left) || !comparison_operand_is_supported(&right) {
            return Err(());
        }
        Ok(Conditional::Comparison {
            left: Box::new(left),
            operator,
            right: Box::new(right),
        })
    }

    fn parse_unary(&mut self) -> Result<Conditional, ()> {
        self.skip_trivia();
        if self.consume("!") {
            Ok(Conditional::Not(Box::new(self.parse_unary()?)))
        } else {
            self.parse_primary()
        }
    }

    fn parse_primary(&mut self) -> Result<Conditional, ()> {
        self.skip_trivia();
        if self.consume("(") {
            let condition = self.parse_or()?;
            self.skip_trivia();
            if !self.consume(")") {
                return Err(());
            }
            Ok(condition)
        } else {
            self.parse_atom()
        }
    }

    fn parse_atom(&mut self) -> Result<Conditional, ()> {
        self.skip_trivia();
        if let Some(literal) = self.parse_literal() {
            return Ok(match literal.as_str() {
                "0" => Conditional::Literal(false),
                "1" => Conditional::Literal(true),
                _ => Conditional::ValueLiteral(literal),
            });
        }
        let name = self.parse_identifier().ok_or(())?;
        if name != "defined" {
            return Ok(Conditional::Macro(name));
        }
        self.skip_trivia();
        let parenthesized = self.consume("(");
        self.skip_trivia();
        let name = self.parse_identifier().ok_or(())?;
        if parenthesized {
            self.skip_trivia();
            if !self.consume(")") {
                return Err(());
            }
        }
        Ok(Conditional::Defined(name))
    }

    fn parse_literal(&mut self) -> Option<String> {
        let rest = &self.input[self.position..];
        let end = if rest.starts_with('\'') {
            macro_character_literal_end(rest)?
        } else {
            macro_integer_literal_end(rest)?
        };
        self.position += end;
        Some(rest[..end].to_string())
    }

    fn parse_identifier(&mut self) -> Option<String> {
        let rest = &self.input[self.position..];
        let (name, _) = split_identifier(rest);
        let name = name?;
        self.position += name.len();
        Some(name)
    }

    fn skip_trivia(&mut self) {
        loop {
            let rest = &self.input[self.position..];
            let trimmed = rest.trim_start_matches(|ch: char| ch.is_ascii_whitespace());
            self.position += rest.len() - trimmed.len();
            if trimmed.starts_with("//") {
                self.position = self.input.len();
                return;
            }
            if let Some(comment) = trimmed.strip_prefix("/*")
                && let Some(end) = comment.find("*/")
            {
                self.position += 2 + end + 2;
                continue;
            }
            return;
        }
    }

    fn consume(&mut self, token: &str) -> bool {
        if self.input[self.position..].starts_with(token) {
            self.position += token.len();
            true
        } else {
            false
        }
    }
}

/// Phase-two splicing precedes comment/directive recognition. Blank padding
/// after each logical line preserves the physical line of later diagnostics.
fn splice_source_lines(source: &str) -> String {
    let mut result = String::with_capacity(source.len());
    let mut pending = 0;
    for line in source.split_inclusive('\n') {
        let content = line.strip_suffix('\n');
        if let Some(content) = content
            && let Some(prefix) = content
                // GCC and Clang also splice when white space separates the
                // backslash from the end of the line.
                .trim_end_matches([' ', '\t', '\r', '\x0b', '\x0c'])
                .strip_suffix('\\')
        {
            result.push_str(prefix);
            pending += 1;
            continue;
        }
        result.push_str(line);
        for _ in 0..pending {
            result.push('\n');
        }
        pending = 0;
    }
    for _ in 0..pending {
        result.push('\n');
    }
    result
}

fn parse_macro_replacement(input: &str) -> Result<String, &'static str> {
    let chars: Vec<_> = input.chars().collect();
    let mut result = String::new();
    let mut index = 0;
    while index < chars.len() {
        let ch = chars[index];
        if ch == '\'' || ch == '"' {
            let start = index;
            index = quoted_literal_end(&chars, index, ch)
                .ok_or("unterminated literal in macro replacement")?;
            result.extend(chars[start..index].iter());
        } else if ch == '/' && chars.get(index + 1) == Some(&'/') {
            break;
        } else if ch == '/' && chars.get(index + 1) == Some(&'*') {
            index = block_comment_end(&chars, index + 2)
                .ok_or("unterminated comment in macro replacement")?;
            result.push(' ');
        } else if ch == '#' {
            return Err("macro stringification and token pasting are not supported");
        } else {
            result.push(ch);
            index += 1;
        }
    }
    Ok(result.trim_end().to_string())
}

fn parse_function_macro_definition(
    name: &str,
    input: &str,
) -> Result<MacroDefinition, &'static str> {
    let Some(close) = input.find(')') else {
        return Err(
            "malformed function-like macro; expected one to three identifier parameters and a replacement",
        );
    };
    let parameters = input[1..close]
        .split(',')
        .map(str::trim)
        .collect::<Vec<_>>();
    if parameters.len() > 3 {
        return Err("function-like macros currently support at most three identifier parameters");
    }
    let mut parameter_names = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let (parameter, trailing) = split_identifier(parameter);
        let Some(parameter) = parameter.filter(|_| trailing_comments_only(trailing)) else {
            return Err(
                "function-like macros currently support one to three identifier parameters",
            );
        };
        if parameter_names.iter().any(|name| name == &parameter) {
            return Err("function-like macro parameter names must be unique");
        }
        parameter_names.push(parameter);
    }
    let replacement = parse_macro_replacement(input[close + 1..].trim_start())?;
    let primitive = classify_kernel_macro(name, &parameter_names, &replacement);
    Ok(MacroDefinition::FunctionLike {
        parameters: parameter_names,
        replacement,
        primitive,
    })
}

/// The macro bodies Click accepts as the sequential kernel access
/// primitives. They are compared after [`normalized_macro_body`], so only
/// whitespace between tokens may differ. A macro with one of these names and
/// any other body is expanded as an ordinary macro, so its own body gives its
/// meaning.
const READ_ONCE_BODY: &str = "({ typeof(x) __value; __value = x; __value; })";
const WRITE_ONCE_BODY: &str =
    "({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })";
const READ_ONCE_HELPER_CALL: &str = "__READ_ONCE(x)";
const WRITE_ONCE_HELPER_CALL: &str = "__WRITE_ONCE(x, value)";
const LIKELY_BODY: &str = "__builtin_expect(!!(x), 1)";
const UNLIKELY_BODY: &str = "__builtin_expect(!!(x), 0)";
const RCU_ASSIGN_POINTER_BODY: &str = "({ typeof(p) __new = (v); WRITE_ONCE(p, __new); })";

/// The local variables the recognized body of `name`, and the `WRITE_ONCE` an
/// `rcu_assign_pointer` calls, declare.
fn kernel_primitive_locals(name: &str) -> &'static [&'static str] {
    match name {
        "rcu_assign_pointer" => &["__new", "__value"],
        _ => &["__value"],
    }
}

/// Whether `text` has `name` as an ordinary identifier. The name of a member
/// after `.` or `->` is not one.
fn mentions_identifier(text: &str, name: &str) -> bool {
    let chars = text.chars().collect::<Vec<_>>();
    let mut index = 0;
    let mut member = false;
    while index < chars.len() {
        let (mut end, identifier) = macro_token(&chars, index);
        if !member && identifier.as_deref() == Some(name) {
            return true;
        }
        // The longest operator is one token: `n-->m` compares `n--` with `m`.
        if let Some(operator) = ["...", "--", "->"].into_iter().find(|operator| {
            chars[index..]
                .iter()
                .copied()
                .take(operator.len())
                .eq(operator.chars())
        }) {
            end = index + operator.len();
        }
        if !chars[index].is_whitespace() {
            member = matches!(chars[index..end], ['.'] | ['-', '>']);
        }
        index = end;
    }
    false
}

/// Whether `replacement` is `form` up to whitespace between tokens.
fn macro_body_is(replacement: &str, form: &str) -> bool {
    normalized_macro_body(replacement) == normalized_macro_body(form)
}

/// Names whose recognized macro definition the C parser reads as a
/// sequential access primitive. Outside such a definition a call spelled
/// with one of them is refused, so the parser never sees one that a
/// recognized macro did not produce.
const KERNEL_PRIMITIVE_NAMES: [&str; 5] = [
    "READ_ONCE",
    "WRITE_ONCE",
    "likely",
    "unlikely",
    "rcu_assign_pointer",
];

/// A macro body with its whitespace removed except between two identifier
/// or number characters, where it separates tokens.
fn normalized_macro_body(replacement: &str) -> String {
    let mut normalized = String::with_capacity(replacement.len());
    let mut pending_space = false;
    for ch in replacement.trim().chars() {
        if ch.is_whitespace() {
            pending_space = true;
            continue;
        }
        if pending_space
            && normalized
                .chars()
                .last()
                .is_some_and(is_identifier_continue)
            && is_identifier_continue(ch)
        {
            normalized.push(' ');
        }
        pending_space = false;
        normalized.push(ch);
    }
    normalized
}

fn classify_kernel_macro(
    name: &str,
    parameters: &[String],
    replacement: &str,
) -> Option<KernelMacro> {
    let is = |form: &str| macro_body_is(replacement, form);
    use KernelMacro::*;
    match name {
        "__READ_ONCE" if parameters == ["x"] && is(READ_ONCE_BODY) => Some(Helper),
        "__WRITE_ONCE" if parameters == ["x", "value"] && is(WRITE_ONCE_BODY) => Some(Helper),
        "READ_ONCE" if parameters == ["x"] && is(READ_ONCE_HELPER_CALL) => Some(ViaReadHelper),
        "WRITE_ONCE" if parameters == ["x", "value"] && is(WRITE_ONCE_HELPER_CALL) => {
            Some(ViaWriteHelper)
        }
        "READ_ONCE" if parameters == ["x"] && is(READ_ONCE_BODY) => Some(Direct),
        "WRITE_ONCE" if parameters == ["x", "value"] && is(WRITE_ONCE_BODY) => Some(Direct),
        "likely" if parameters == ["x"] && is(LIKELY_BODY) => Some(Direct),
        "unlikely" if parameters == ["x"] && is(UNLIKELY_BODY) => Some(Direct),
        "rcu_assign_pointer" if parameters == ["p", "v"] && is(RCU_ASSIGN_POINTER_BODY) => {
            Some(ViaWriteOnce)
        }
        _ => None,
    }
}

/// Whether the macros a recognized primitive definition delegates to are,
/// where it is used, the recognized definitions too. `READ_ONCE(x)` spelled
/// `__READ_ONCE(x)` needs the recognized `__READ_ONCE` body, and
/// `rcu_assign_pointer` needs a recognized `WRITE_ONCE`. Otherwise the macro
/// is expanded as written.
fn kernel_primitive_is_grounded(
    primitive: KernelMacro,
    macros: &BTreeMap<String, MacroDefinition>,
) -> bool {
    use KernelMacro::*;
    let current = |name: &str| match macros.get(name) {
        Some(MacroDefinition::FunctionLike { primitive, .. }) => *primitive,
        _ => None,
    };
    match primitive {
        Helper => false,
        Direct => true,
        ViaReadHelper => current("__READ_ONCE") == Some(Helper),
        ViaWriteHelper => current("__WRITE_ONCE") == Some(Helper),
        ViaWriteOnce => {
            current("WRITE_ONCE").is_some_and(|write| kernel_primitive_is_grounded(write, macros))
        }
    }
}

fn preprocessor_literal_value(literal: &str) -> Option<u64> {
    if literal.starts_with('\'') {
        return preprocessor_character_literal_value(literal);
    }
    let end = macro_integer_literal_end(literal)?;
    (end == literal.len()).then(|| preprocessor_integer_literal_value(literal, end))?
}

fn preprocessor_integer_literal_value(literal: &str, end: usize) -> Option<u64> {
    let bytes = literal.as_bytes();
    let (digit_start, radix, digit_end) = if bytes.starts_with(b"0x") || bytes.starts_with(b"0X") {
        let mut digit_end = 2;
        while bytes.get(digit_end).is_some_and(u8::is_ascii_hexdigit) {
            digit_end += 1;
        }
        (2, 16, digit_end)
    } else {
        let mut digit_end = 0;
        while bytes.get(digit_end).is_some_and(u8::is_ascii_digit) {
            digit_end += 1;
        }
        let radix = if digit_end > 1 && bytes.first() == Some(&b'0') {
            8
        } else {
            10
        };
        (0, radix, digit_end)
    };
    (digit_end <= end).then(|| u64::from_str_radix(&literal[digit_start..digit_end], radix).ok())?
}

fn preprocessor_character_literal_value(literal: &str) -> Option<u64> {
    let end = macro_character_literal_end(literal)?;
    if end != literal.len() {
        return None;
    }
    let chars = literal.chars().collect::<Vec<_>>();
    let value = if chars.get(1) == Some(&'\\') {
        match chars.get(2).copied()? {
            'n' => b'\n',
            'r' => b'\r',
            't' => b'\t',
            '0' => b'\0',
            '\\' => b'\\',
            '\'' => b'\'',
            '"' => b'"',
            _ => return None,
        }
    } else {
        chars
            .get(1)
            .copied()?
            .is_ascii()
            .then_some(chars[1] as u8)?
    };
    Some(u64::from(value))
}

fn macro_integer_literal_end(input: &str) -> Option<usize> {
    let bytes = input.as_bytes();
    let mut end = if bytes.first() == Some(&b'0') && matches!(bytes.get(1), Some(b'x') | Some(b'X'))
    {
        2
    } else if bytes.first().is_some_and(u8::is_ascii_digit) {
        1
    } else {
        return None;
    };
    let digit_end = end;
    if digit_end == 2 {
        while bytes.get(end).is_some_and(u8::is_ascii_hexdigit) {
            end += 1;
        }
        if end == digit_end {
            return None;
        }
    } else {
        while bytes.get(end).is_some_and(u8::is_ascii_digit) {
            end += 1;
        }
    }
    let suffix_start = end;
    while bytes.get(end).is_some_and(u8::is_ascii_alphabetic) {
        end += 1;
    }
    let suffix = &input[suffix_start..end];
    let normalized_suffix = suffix.to_ascii_lowercase();
    if suffix.contains("lL")
        || suffix.contains("Ll")
        || !matches!(
            normalized_suffix.as_str(),
            "" | "u" | "l" | "ll" | "ul" | "lu" | "ull" | "llu"
        )
    {
        return None;
    }
    if digit_end == 1 && input.starts_with('0') && end > 2 {
        let digits = &input[1..suffix_start];
        if digits.bytes().any(|digit| !(b'0'..=b'7').contains(&digit)) {
            return None;
        }
    }
    Some(end)
}

fn macro_character_literal_end(input: &str) -> Option<usize> {
    let chars = input.char_indices().collect::<Vec<_>>();
    let (_, first) = chars.get(1).copied()?;
    let quote_index = if first == '\\' {
        let (_, escaped) = chars.get(2).copied()?;
        if !matches!(escaped, 'n' | 'r' | 't' | '0' | '\\' | '\'' | '"') {
            return None;
        }
        3
    } else {
        if !first.is_ascii() || first == '\'' || first == '\n' {
            return None;
        }
        2
    };
    let (end, quote) = chars.get(quote_index).copied()?;
    (quote == '\'').then_some(end + quote.len_utf8())
}

/// Expands one line. `trailing_name` is the function-like macro whose name
/// ends the text before the line, and then the text after it.
fn expand_macros_in_line(
    line: &str,
    macros: &BTreeMap<String, MacroDefinition>,
    in_block_comment: &mut bool,
    trailing_name: &mut Option<String>,
) -> Result<String, String> {
    if let Some(content) = leading_content(line, &mut in_block_comment.clone())
        && let Some(invoked) = trailing_name.take()
        && content.starts_with('(')
    {
        return Err(format!(
            "the invocation of function-like macro `{invoked}` starts on another line than its name; this is not supported"
        ));
    }
    let mut state = MacroExpansionState::default();
    let expanded = expand_macro_text(line, macros, in_block_comment, &mut state)?;
    if state.trailing_name.is_some() {
        *trailing_name = state.trailing_name;
    }
    Ok(expanded)
}

#[derive(Default)]
struct MacroExpansionState {
    active: Vec<String>,
    scanned_bytes: usize,
    /// The function-like macro whose name, not yet invoked, is the last token
    /// of the text just expanded. A `(` that follows the text invokes it.
    trailing_name: Option<String>,
    /// Whether the text just expanded kept a name because its own macro was
    /// being replaced. C never replaces such a name again (C11 6.10.3.4p2),
    /// but the expanded text does not record which names those are.
    kept_name: bool,
}

const MAX_MACRO_EXPANSION_DEPTH: usize = 64;
const MAX_MACRO_EXPANSION_BYTES: usize = 1_048_576;
const MAX_MACRO_EXPANSION_WORK: usize = 4 * MAX_MACRO_EXPANSION_BYTES;

fn expand_macro_text(
    text: &str,
    macros: &BTreeMap<String, MacroDefinition>,
    in_block_comment: &mut bool,
    state: &mut MacroExpansionState,
) -> Result<String, String> {
    state.scanned_bytes = state.scanned_bytes.saturating_add(text.len());
    if state.scanned_bytes > MAX_MACRO_EXPANSION_WORK {
        return Err("macro expansion exceeds the four-megabyte scan-work limit".to_string());
    }
    if text.len() > MAX_MACRO_EXPANSION_BYTES {
        return Err("macro expansion exceeds the one-megabyte output limit".to_string());
    }
    let chars = text.chars().collect::<Vec<_>>();
    let mut expanded = String::with_capacity(text.len());
    let mut trailing_name = None;
    let mut index = 0;
    while index < chars.len() {
        if expanded.len() > MAX_MACRO_EXPANSION_BYTES {
            return Err("macro expansion exceeds the one-megabyte output limit".to_string());
        }
        if *in_block_comment {
            let start = index;
            let Some(end) = block_comment_end(&chars, index) else {
                expanded.extend(chars[start..].iter().copied());
                break;
            };
            index = end;
            expanded.extend(chars[start..index].iter().copied());
            *in_block_comment = false;
            continue;
        }
        if chars[index] == '/' && chars.get(index + 1) == Some(&'/') {
            expanded.extend(chars[index..].iter().copied());
            break;
        }
        if chars[index] == '/' && chars.get(index + 1) == Some(&'*') {
            let start = index;
            index += 2;
            *in_block_comment = true;
            expanded.extend(chars[start..index].iter().copied());
            continue;
        }
        let start = index;
        let (end, identifier) = macro_token(&chars, start);
        index = end;
        let Some(name) = identifier else {
            if !chars[start].is_whitespace() {
                trailing_name = None;
            }
            expanded.extend(&chars[start..index]);
            continue;
        };
        trailing_name = None;
        match macros.get(&name) {
            Some(MacroDefinition::HeaderGuard) => {
                append_macro_tokens(&mut expanded, " ", chars.get(index).copied());
            }
            None => {
                if KERNEL_PRIMITIVE_NAMES.contains(&name.as_str())
                    && macro_invocation_open(&chars, index).is_some()
                {
                    return Err(format!(
                        "`{name}` is called here without a recognized `#define {name}`; \
                        Click reads `{name}` as a sequential access primitive only through \
                        one of the definitions in the C reference"
                    ));
                }
                expanded.push_str(&name);
            }
            Some(MacroDefinition::ObjectLike(value)) if state.active.last() == Some(&name) => {
                // Suppress direct self-reference in object-like replacements (C11 6.10.3.4).
                // Replacing `#define A A` again would change nothing.
                state.kept_name |= value.trim() != name;
                expanded.push_str(&name);
            }
            Some(MacroDefinition::ObjectLike(value)) => {
                let replacement = expand_macro_replacement(&name, value, macros, state)?;
                trailing_name = state.trailing_name.take();
                reject_invocation_past_replacement(&name, &trailing_name, &chars, index)?;
                append_macro_tokens(&mut expanded, &replacement, chars.get(index).copied());
            }
            Some(MacroDefinition::FunctionLike {
                parameters,
                replacement,
                primitive,
            }) => {
                let Some(open) = macro_invocation_open(&chars, index) else {
                    expanded.push_str(&name);
                    if state.active.contains(&name) {
                        state.kept_name = true;
                    } else {
                        trailing_name = Some(name);
                    }
                    continue;
                };
                let (arguments, end) = parse_macro_arguments(&chars, open, &name)?;
                let grounded =
                    primitive.is_some_and(|kind| kernel_primitive_is_grounded(kind, macros));
                if !grounded
                    && (arguments.len() != parameters.len()
                        || arguments.iter().any(|a| a.trim().is_empty()))
                {
                    if parameters.len() == 1 {
                        return Err(format!(
                            "macro `{name}` expects exactly one non-empty argument"
                        ));
                    }
                    return Err(format!(
                        "macro `{name}` expects exactly {} non-empty arguments",
                        parameters.len()
                    ));
                }
                let kept_name = std::mem::take(&mut state.kept_name);
                let arguments = arguments
                    .iter()
                    .map(|a| expand_macro_text(a.trim(), macros, &mut false, state))
                    .collect::<Result<Vec<_>, _>>()?;
                // An argument that names the local a primitive's body declares
                // means that local in C, so the body is expanded as written.
                let modeled = grounded
                    && (arguments.len() != parameters.len()
                        || !kernel_primitive_locals(&name)
                            .iter()
                            .any(|local| arguments.iter().any(|a| mentions_identifier(a, local))));
                // The replacement is scanned again with the expanded
                // arguments in it, which would replace a kept name.
                if state.kept_name && !modeled {
                    return Err(format!(
                        "a self-referential macro in an argument of macro `{name}` is not supported"
                    ));
                }
                state.kept_name |= kept_name;
                let replacement = if modeled {
                    format!("{name}({})", arguments.join(", "))
                } else {
                    let substituted =
                        substitute_macro_parameters(replacement, parameters, &arguments);
                    let replacement = expand_macro_replacement(&name, &substituted, macros, state)?;
                    trailing_name = state.trailing_name.take();
                    reject_invocation_past_replacement(&name, &trailing_name, &chars, end)?;
                    replacement
                };
                append_macro_tokens(&mut expanded, &replacement, chars.get(end).copied());
                index = end;
            }
        }
    }
    if expanded.len() > MAX_MACRO_EXPANSION_BYTES {
        return Err("macro expansion exceeds the one-megabyte output limit".to_string());
    }
    state.trailing_name = trailing_name;
    Ok(expanded)
}

/// C continues the search for an invocation's `(` past the end of a
/// replacement. Such an invocation is refused, not left as a function call.
fn reject_invocation_past_replacement(
    name: &str,
    trailing_name: &Option<String>,
    chars: &[char],
    index: usize,
) -> Result<(), String> {
    match trailing_name {
        Some(invoked) if macro_invocation_open(chars, index).is_some() => Err(format!(
            "macro `{name}` expands to the name of function-like macro `{invoked}`, which the following `(` invokes; this is not supported"
        )),
        _ => Ok(()),
    }
}

/// Substitution retains preprocessing-token boundaries: `PLUS+` with a
/// replacement of `+` must not turn into the increment operator.
fn append_macro_tokens(output: &mut String, replacement: &str, next: Option<char>) {
    fn needs_space(left: Option<char>, right: Option<char>) -> bool {
        let boundary = |ch: char| ch.is_whitespace() || "(){}[],;".contains(ch);
        left.zip(right)
            .is_some_and(|(left, right)| !boundary(left) && !boundary(right))
    }
    if needs_space(output.chars().next_back(), replacement.chars().next()) {
        output.push(' ');
    }
    output.push_str(replacement);
    if needs_space(output.chars().next_back(), next) {
        output.push(' ');
    }
}

fn expand_macro_replacement(
    name: &str,
    replacement: &str,
    macros: &BTreeMap<String, MacroDefinition>,
    state: &mut MacroExpansionState,
) -> Result<String, String> {
    enter_macro(name, state)?;
    let mut replacement_comments = false;
    let result = expand_macro_text(replacement, macros, &mut replacement_comments, state);
    state.active.pop();
    result
}

fn enter_macro(name: &str, state: &mut MacroExpansionState) -> Result<(), String> {
    if state.active.iter().any(|active| active == name) {
        return Err(format!(
            "recursive macro expansion involving `{name}` is not supported"
        ));
    }
    if state.active.len() >= MAX_MACRO_EXPANSION_DEPTH {
        return Err(format!(
            "macro expansion exceeded the depth limit of {MAX_MACRO_EXPANSION_DEPTH}"
        ));
    }
    state.active.push(name.to_string());
    Ok(())
}

/// Scan from just after the opener, or the start of a continuation line.
fn block_comment_end(chars: &[char], start: usize) -> Option<usize> {
    chars[start..]
        .windows(2)
        .position(|pair| pair == ['*', '/'])
        .map(|offset| start + offset + 2)
}

fn macro_invocation_open(chars: &[char], mut index: usize) -> Option<usize> {
    loop {
        while chars.get(index).is_some_and(char::is_ascii_whitespace) {
            index += 1;
        }
        if chars.get(index) == Some(&'/') && chars.get(index + 1) == Some(&'*') {
            index = block_comment_end(chars, index + 2)?;
            continue;
        }
        return (chars.get(index) == Some(&'(')).then_some(index);
    }
}

fn parse_macro_arguments(
    chars: &[char],
    open: usize,
    name: &str,
) -> Result<(Vec<String>, usize), String> {
    let mut arguments = Vec::new();
    let mut argument_start = open + 1;
    let mut nested_parentheses = 0;
    let mut index = open + 1;
    while index < chars.len() {
        if chars[index] == '\'' || chars[index] == '"' {
            index = quoted_literal_end(chars, index, chars[index]).unwrap_or(chars.len());
            continue;
        }
        if chars[index] == '/' && chars.get(index + 1) == Some(&'/') {
            return Err(format!(
                "unterminated invocation of function-like macro `{name}`"
            ));
        }
        if chars[index] == '/' && chars.get(index + 1) == Some(&'*') {
            // A bare opener at end of line leaves the invocation unterminated.
            if index + 2 == chars.len() {
                break;
            }
            index = block_comment_end(chars, index + 2).ok_or_else(|| {
                format!("unterminated comment in invocation of function-like macro `{name}`")
            })?;
            continue;
        }
        match chars[index] {
            '(' => nested_parentheses += 1,
            ')' if nested_parentheses == 0 => {
                arguments.push(chars[argument_start..index].iter().collect());
                return Ok((arguments, index + 1));
            }
            ')' => nested_parentheses -= 1,
            ',' if nested_parentheses == 0 => {
                arguments.push(chars[argument_start..index].iter().collect());
                argument_start = index + 1;
            }
            _ => {}
        }
        index += 1;
    }
    Err(format!(
        "unterminated invocation of function-like macro `{name}`"
    ))
}

fn substitute_macro_parameters(
    replacement: &str,
    parameters: &[String],
    arguments: &[String],
) -> String {
    let chars = replacement.chars().collect::<Vec<_>>();
    let mut expanded = String::with_capacity(replacement.len());
    let mut index = 0;
    while index < chars.len() {
        if chars[index] == '/' && chars.get(index + 1) == Some(&'/') {
            expanded.extend(chars[index..].iter().copied());
            break;
        }
        if chars[index] == '/' && chars.get(index + 1) == Some(&'*') {
            let start = index;
            index = block_comment_end(&chars, index + 2).unwrap_or(chars.len());
            expanded.extend(chars[start..index].iter().copied());
            continue;
        }
        let start = index;
        let (end, identifier) = macro_token(&chars, start);
        index = end;
        let Some(name) = identifier else {
            expanded.extend(&chars[start..index]);
            continue;
        };
        if let Some(parameter_index) = parameters.iter().position(|parameter| parameter == &name) {
            append_macro_tokens(
                &mut expanded,
                &arguments[parameter_index],
                chars.get(index).copied(),
            );
        } else {
            expanded.push_str(&name);
        }
    }
    expanded
}

/// Return the next token boundary and its name if substitution is possible.
/// Callers handle comments because only expansion tracks them across lines.
fn macro_token(chars: &[char], start: usize) -> (usize, Option<String>) {
    if matches!(chars[start], '\'' | '"') {
        return (
            quoted_literal_end(chars, start, chars[start]).unwrap_or(chars.len()),
            None,
        );
    }
    if let Some(end) = preprocessing_number_end(chars, start) {
        return (end, None);
    }
    let mut end = start + 1;
    if !is_identifier_start(chars[start]) {
        return (end, None);
    }
    while end < chars.len() && is_identifier_continue(chars[end]) {
        end += 1;
    }
    let name = chars[start..end].iter().collect::<String>();
    let prefix = matches!(name.as_str(), "L" | "u" | "u8" | "U")
        && matches!(chars.get(end), Some('\'' | '"'));
    (end, (!prefix).then_some(name))
}

// Preprocessing numbers are single tokens even when letters match macro names
// or parameters. Their spelling is validated later by the C parser.
fn preprocessing_number_end(chars: &[char], start: usize) -> Option<usize> {
    if !chars[start].is_ascii_digit()
        && !(chars[start] == '.' && chars.get(start + 1).is_some_and(char::is_ascii_digit))
    {
        return None;
    }
    let mut index = start + 1;
    while index < chars.len()
        && (is_identifier_continue(chars[index])
            || chars[index] == '.'
            || (matches!(chars[index], '+' | '-')
                && matches!(chars[index - 1], 'e' | 'E' | 'p' | 'P')))
    {
        index += 1;
    }
    Some(index)
}

fn quoted_literal_end(chars: &[char], start: usize, quote: char) -> Option<usize> {
    let mut index = start + 1;
    while index < chars.len() {
        if chars[index] == '\\' {
            index += 2;
        } else if chars[index] == quote {
            return Some(index + 1);
        } else {
            index += 1;
        }
    }
    None
}

fn is_identifier_start(character: char) -> bool {
    character == '_' || character.is_ascii_alphabetic()
}

fn is_identifier_continue(character: char) -> bool {
    character == '_' || character.is_ascii_alphanumeric()
}

fn split_identifier(input: &str) -> (Option<String>, &str) {
    if !input.starts_with(is_identifier_start) {
        return (None, input);
    }
    let rest = input.trim_start_matches(is_identifier_continue);
    (Some(input[..input.len() - rest.len()].to_owned()), rest)
}

fn trailing_comments_only(mut input: &str) -> bool {
    loop {
        input = input.trim_start();
        if input.is_empty() || input.starts_with("//") {
            return true;
        }
        if let Some(rest) = input.strip_prefix("/*") {
            let Some(end) = rest.find("*/") else {
                return false;
            };
            input = &rest[end + 2..];
            continue;
        }
        return false;
    }
}

fn leading_content<'a>(mut line: &'a str, in_block_comment: &mut bool) -> Option<&'a str> {
    loop {
        if *in_block_comment {
            let (_, rest) = line.split_once("*/")?;
            *in_block_comment = false;
            line = rest;
        }
        line = line.trim_start_matches(|ch: char| ch.is_ascii_whitespace());
        if let Some(rest) = line.strip_prefix("/*") {
            *in_block_comment = true;
            line = rest;
            continue;
        }
        return (!line.is_empty() && !line.starts_with("//")).then_some(line);
    }
}

/// Whether a block comment that starts on `content` is still open at its end.
fn opens_block_comment(content: &str) -> bool {
    // Most lines have no comment and need no scan of their literals.
    if !content.contains("/*") {
        return false;
    }
    let chars = content.chars().collect::<Vec<_>>();
    let mut index = 0;
    while let Some(&ch) = chars.get(index) {
        match (ch, chars.get(index + 1)) {
            ('/', Some('/')) => return false,
            ('/', Some('*')) => match block_comment_end(&chars, index + 2) {
                Some(end) => index = end,
                None => return true,
            },
            ('"' | '\'', _) => match quoted_literal_end(&chars, index, ch) {
                Some(end) => index = end,
                // An unmatched quote takes the rest of its line.
                None => return false,
            },
            _ => index += 1,
        }
    }
    false
}

fn resolve_include_path(
    source_path: &str,
    line_number: usize,
    include: &str,
    is_symlink: &dyn Fn(&str) -> bool,
) -> Result<String, CSourceError> {
    if Path::new(include).is_absolute() {
        return Err(CSourceError::new(
            source_path,
            line_number,
            "absolute header paths are not supported",
        ));
    }
    let parent = Path::new(source_path)
        .parent()
        .unwrap_or_else(|| Path::new(""));
    let mut components = Vec::new();
    for component in parent.components().chain(Path::new(include).components()) {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if components.last().is_some_and(|part| part != "..") {
                    // A compiler opens `link/..` as the parent of the link's target.
                    if is_symlink(&components.join("/")) {
                        return Err(CSourceError::new(
                            source_path,
                            line_number,
                            format!(
                                "`#include \"{include}\"` steps back over the symbolic link `{}`, so it may name another file than its text does; include the header by a path without the link",
                                components.join("/")
                            ),
                        ));
                    }
                    components.pop();
                } else {
                    components.push("..".to_string());
                }
            }
            Component::Normal(part) => components.push(part.to_string_lossy().into_owned()),
            Component::RootDir | Component::Prefix(_) => {
                return Err(CSourceError::new(
                    source_path,
                    line_number,
                    "absolute header paths are not supported",
                ));
            }
        }
    }
    Ok(components.join("/"))
}

fn lookup_source<'a>(sources: &BTreeMap<&'a str, &'a str>, source_path: &str) -> Option<&'a str> {
    sources.get(source_path).copied().or_else(|| {
        sources.iter().find_map(|(candidate, source)| {
            let normalized = normalize_path(candidate);
            (normalized == source_path).then_some(*source)
        })
    })
}

fn normalize_path(path: &str) -> String {
    let mut components = Vec::new();
    for component in Path::new(path).components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if components.last().is_some_and(|part| part != "..") {
                    components.pop();
                } else {
                    components.push("..".to_string());
                }
            }
            Component::Normal(part) => components.push(part.to_string_lossy().into_owned()),
            Component::RootDir | Component::Prefix(_) => {}
        }
    }
    components.join("/")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_include_paths_resolve_relative_to_including_file() {
        assert_eq!(
            local_include_paths("src/main.c", "#include \"../include/types.h\"\n").unwrap(),
            ["include/types.h"]
        );
    }

    #[test]
    fn include_expansion_collects_transitive_headers() {
        let sources = BTreeMap::from([
            (
                "src/main.c",
                "#include \"../include/types.h\"\nint32 main() { return 0; }\n",
            ),
            (
                "include/types.h",
                "#include \"common.h\"\nstruct pair { int32 value; };\n",
            ),
            ("include/common.h", "typedef int32 index_t;\n"),
        ]);
        let expanded = expand_includes("src/main.c", &sources).unwrap();
        assert!(expanded.source().contains("typedef int32 index_t;"));
        assert!(expanded.source().contains("struct pair { int32 value; };"));
        assert_eq!(
            expanded.dependencies(),
            &BTreeSet::from([
                "include/common.h".to_string(),
                "include/types.h".to_string()
            ])
        );
    }

    #[test]
    fn guarded_headers_expand_only_once_through_a_diamond() {
        let sources = BTreeMap::from([
            ("main.c", "#include \"left.h\"\n#include \"right.h\"\n"),
            (
                "left.h",
                "#ifndef LEFT_H\n#define LEFT_H\n#include \"common.h\"\ntypedef int32 left_t;\n#endif\n",
            ),
            (
                "right.h",
                "#ifndef RIGHT_H\n#define RIGHT_H\n#include \"common.h\"\ntypedef int32 right_t;\n#endif\n",
            ),
            (
                "common.h",
                "#ifndef COMMON_H\n#define COMMON_H\ntypedef int32 shared_t;\n#endif\n",
            ),
        ]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert_eq!(
            expanded.source().matches("typedef int32 shared_t;").count(),
            1
        );
        assert_eq!(
            expanded.source().matches("typedef int32 left_t;").count(),
            1
        );
        assert_eq!(
            expanded.source().matches("typedef int32 right_t;").count(),
            1
        );
    }

    #[test]
    fn pragma_once_headers_expand_only_once() {
        for separator in [" ", "\t", "  ", " \t ", "\x0b", "\x0c"] {
            let header =
                format!("#pragma{separator}once /* header guard */\ntypedef int32 shared_t;\n");
            let sources = BTreeMap::from([
                ("main.c", "#include \"left.h\"\n#include \"right.h\"\n"),
                ("left.h", "#include \"common.h\"\n"),
                ("right.h", "#include \"common.h\"\n"),
                ("common.h", header.as_str()),
            ]);
            let expanded = expand_includes("main.c", &sources).expect(&header);
            assert_eq!(
                expanded.source().matches("typedef int32 shared_t;").count(),
                1,
                "{header}"
            );
        }
    }

    /// Compilers apply `#pragma once` to the file, whatever name reaches it.
    #[test]
    fn a_pragma_once_header_is_included_by_one_name() {
        let root = "#include \"x.h\"\n#undef V\n#define V 5\n#include \"y.h\"\nint f(void) { return V; }\n";
        let once = "#pragma once\n#undef V\n#define V 7\n";
        let expand = |x, y| {
            expand_includes(
                "main.c",
                &BTreeMap::from([("main.c", root), ("x.h", x), ("y.h", y)]),
            )
        };
        let error = expand(once, once).unwrap_err().to_string();
        assert!(
            error.contains("`y.h` has the same text as `x.h`"),
            "{error}"
        );
        let other = "#pragma once\n#undef V\n#define V 9\n";
        assert!(expand(once, other).unwrap().source().contains("return 9;"));
        let unguarded = "#undef V\n#define V 7\n";
        let expanded = expand(unguarded, unguarded).unwrap();
        assert!(expanded.source().contains("return 7;"));
    }

    #[test]
    fn pragma_once_requires_separate_words_and_no_extra_tokens() {
        for directive in [
            "pragmaonce",
            "pragma onceX",
            "pragma once more",
            "pragma twice",
        ] {
            let source = format!("#{directive}\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let error = expand_includes("main.c", &sources).expect_err(&source);
            assert!(
                error
                    .to_string()
                    .contains("unsupported preprocessor directive"),
                "{error}"
            );
        }
    }

    #[test]
    fn modeled_system_headers_are_ignored_during_expansion() {
        let sources = BTreeMap::from([(
            "main.c",
            "#include <stdint.h>\nint32_t run(uint8_t value) { return value; }\n",
        )]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(!expanded.source().contains("#include <stdint.h>"));
        assert!(expanded.source().contains("int32_t run(uint8_t value)"));
        assert!(expanded.dependencies().is_empty());
        assert!(
            local_include_paths("main.c", sources["main.c"])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn literal_macros_expand_across_headers_without_touching_comments_or_literals() {
        let sources = BTreeMap::from([
            (
                "main.c",
                "#include \"config.h\"\nint32 run(int32 value) { return value + LIMIT; }\n",
            ),
            (
                "config.h",
                "#ifndef CONFIG_H\n#define CONFIG_H\n#define LIMIT 4\n#define MARKER '\\0'\n#endif\n",
            ),
        ]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("return value + 4;"));
        assert!(!expanded.source().contains("#define LIMIT"));

        let source = "#define LIMIT 4\nint32 run() { /* LIMIT */ return LIMIT + '\\0'; }\n";
        let expanded = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap();
        assert!(
            expanded
                .source()
                .contains("int32 run() { /* LIMIT */ return 4 + '\\0'; }")
        );
    }

    #[test]
    fn object_macros_expand_expressions_strings_aliases_and_comments() {
        let source = "#define MINOR 17\n#define NUM ((MINOR << 8) | 0) // note\n#define EXPORT extern\n#define VERSION \"0.17 # MINOR\"\n#define JOIN a/**/b\nEXPORT int version() { return NUM; }\nVERSION JOIN\n";
        let expanded = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap();
        assert!(
            expanded
                .source()
                .contains("extern int version() { return ((17 << 8) | 0); }")
        );
        assert!(expanded.source().contains("\"0.17 # MINOR\" a b"));
    }

    #[test]
    fn splicing_precedes_comments_and_preserves_later_diagnostic_lines() {
        let source = "#define VALUE \\\n(1 + \\\r\n2)\nint run() { return VAL\\\nUE; }\n// hidden \\\n#define BAD 4\nBAD\n";
        let expanded = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap();
        assert!(expanded.source().contains("return (1 + 2);"));
        assert!(expanded.source().ends_with("BAD\n"));
        let error = local_include_paths("main.c", "#define A \\\n1\n#error no\n").unwrap_err();
        assert!(error.to_string().starts_with("main.c:3:"));
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn object_macro_recursion_and_amplification_are_bounded() {
        let source = "#define A B\n#define B A\nA\n";
        let error = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap_err();
        assert!(error.to_string().contains("recursive macro expansion"));
        let mut source = String::from("#define M0 1234567890\n");
        for i in 1..=18 {
            source.push_str(&format!("#define M{i} M{} M{}\n", i - 1, i - 1));
        }
        source.push_str("M18\n");
        let error =
            expand_includes("main.c", &BTreeMap::from([("main.c", source.as_str())])).unwrap_err();
        assert!(error.to_string().contains("macro expansion exceeds"));
        let mut macros = BTreeMap::from([
            (
                "EMPTY".to_string(),
                MacroDefinition::FunctionLike {
                    parameters: vec!["x".to_string()],
                    replacement: String::new(),
                    primitive: None,
                },
            ),
            (
                "M0".to_string(),
                MacroDefinition::ObjectLike("EMPTY(1)".to_string()),
            ),
        ]);
        for i in 1..=30 {
            macros.insert(
                format!("M{i}"),
                MacroDefinition::ObjectLike(format!("M{} M{}", i - 1, i - 1)),
            );
        }
        // Exercise the work boundary deterministically without spending the
        // whole production budget on empty-output expansion in every gate.
        let mut state = MacroExpansionState {
            scanned_bytes: MAX_MACRO_EXPANSION_WORK - 1024,
            ..MacroExpansionState::default()
        };
        let error = expand_macro_text("M30", &macros, &mut false, &mut state).unwrap_err();
        assert!(error.to_string().contains("scan-work limit"));
    }

    #[test]
    fn macro_substitution_keeps_preprocessing_token_boundaries() {
        let source = "#define PLUS +\n#define SLASH /\n#define xFF 2\n#define L 1\nPLUS+ SLASH* 0xFF L\"wide\"\n";
        let expanded = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap();
        assert!(expanded.source().contains("+ + / * 0xFF L\"wide\""));
    }

    #[test]
    fn linux_style_kernel_access_macros_preserve_checked_spellings() {
        let source = r#"
#define __READ_ONCE(x) ({ typeof(x) __value; __value = x; __value; })
#define READ_ONCE(x) __READ_ONCE(x)
#define __WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define WRITE_ONCE(x, value) __WRITE_ONCE(x, value)
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)
#define rcu_assign_pointer(p, v) ({ typeof(p) __new = (v); WRITE_ONCE(p, __new); })
int32 run(int32 value) {
    value = WRITE_ONCE(value, likely(value) + 1);
    rcu_assign_pointer(value, value);
    if (unlikely(value == 2)) return READ_ONCE(value);
    return 0;
}
"#;
        let expanded = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap();
        assert!(
            expanded
                .source()
                .contains("WRITE_ONCE(value, likely(value) + 1)")
        );
        assert!(expanded.source().contains("READ_ONCE(value)"));
        assert!(expanded.source().contains("rcu_assign_pointer"));
        assert!(!expanded.source().contains("typeof(x)"));
    }

    #[test]
    fn kernel_macros_follow_the_current_helper_definition() {
        let source = format!(
            "#define READ_ONCE(x) __READ_ONCE(x)\n#define __READ_ONCE(x) {READ_ONCE_BODY}\nREAD_ONCE(a)\n#undef __READ_ONCE\n#define __READ_ONCE(x) fallback(x)\nREAD_ONCE(b)\n"
        );
        let expanded =
            expand_includes("main.c", &BTreeMap::from([("main.c", source.as_str())])).unwrap();
        assert_eq!(
            expanded
                .source()
                .lines()
                .filter(|line| !line.is_empty())
                .collect::<Vec<_>>(),
            ["READ_ONCE(a)", "fallback(b)"]
        );
    }

    #[test]
    fn a_kernel_macro_argument_naming_the_body_local_expands_as_written() {
        let source = format!(
            "#define V __value\n#define READ_ONCE(x) {READ_ONCE_BODY}\nREAD_ONCE(my__value)\nREAD_ONCE(q->__value)\nREAD_ONCE(p[V])\n"
        );
        let expanded =
            expand_includes("main.c", &BTreeMap::from([("main.c", source.as_str())])).unwrap();
        assert_eq!(
            expanded
                .source()
                .lines()
                .filter(|line| !line.is_empty())
                .collect::<Vec<_>>(),
            [
                "READ_ONCE(my__value)",
                "READ_ONCE(q->__value)",
                "({ typeof(p[__value]) __value; __value = p[__value]; __value; })"
            ]
        );
    }

    #[test]
    fn a_member_name_is_recognized_after_whole_operators() {
        for (text, mentioned) in [
            ("q->v", false),
            ("q -> v", false),
            ("q.v", false),
            ("n-- ->v", false),
            ("n-->v", true),
            ("n-- >v", true),
            ("n- >v", true),
            ("n--->v", false),
            ("n>-v", true),
            ("n...v", true),
            ("1. ?0:v", true),
        ] {
            assert_eq!(mentions_identifier(text, "v"), mentioned, "{text}");
        }
    }

    #[test]
    fn pinned_jsonc_header_and_source_parse_for_kernel_target() {
        let sources = BTreeMap::from([
            (
                "json_c_version.c",
                include_str!("../../../examples/jsonc-existing-source/json_c_version.c"),
            ),
            (
                "json_c_version.h",
                include_str!("../../../examples/jsonc-existing-source/json_c_version.h"),
            ),
            (
                "config.h",
                include_str!("../../../examples/jsonc-existing-source/config.h"),
            ),
        ]);
        let expanded = expand_includes("json_c_version.c", &sources).unwrap();
        assert!(expanded.source().contains("return \"0.17\";"));
        assert!(
            expanded
                .source()
                .contains("return ((0 << 16) | (17 << 8) | 0);")
        );
        let functions = crate::languages::c::syntax::parse_functions_for_source(
            expanded.source(),
            "json_c_version.c",
        )
        .unwrap();
        assert_eq!(functions.len(), 2);
        assert!(functions[0].return_pointee_is_constant());
        assert!(!functions[1].return_pointee_is_constant());
    }

    #[test]
    fn void_parameter_lists_mean_no_parameters_but_void_objects_are_rejected() {
        use super::ExpandedLineMap;
        use crate::languages::c::syntax::{parse_functions, validate_header};
        validate_header("extern int version(void);", &ExpandedLineMap::empty()).unwrap();
        parse_functions("int version(void) { return 17; }").unwrap();
        for parameters in ["void value", "int x, void", "void, int x", "const void"] {
            let source = format!("int version({parameters}) {{ return 17; }}");
            assert!(parse_functions(&source).is_err(), "{source}");
        }
    }

    #[test]
    fn macro_redefinitions_and_unsupported_replacements_are_rejected() {
        let redefined = BTreeMap::from([(
            "main.c",
            "#define LIMIT 4\n#define LIMIT 5\nint32 run() { return LIMIT; }\n",
        )]);
        let error = expand_includes("main.c", &redefined).unwrap_err();
        assert!(error.to_string().contains("macro `LIMIT` is redefined"));

        let cases = [
            ("#define LIMIT first ## second\n", "token pasting"),
            (
                "#define LIMIT(first, second, third, fourth) first\n",
                "at most three identifier parameters",
            ),
            (
                "#define LIMIT(value, value) value\n",
                "parameter names must be unique",
            ),
            (
                "#define LIMIT(value) #value\n",
                "stringification and token pasting are not supported",
            ),
        ];
        for (source, expected) in cases {
            let error = local_include_paths("main.c", source).unwrap_err();
            assert!(error.to_string().contains(expected));
        }
    }

    #[test]
    fn macro_parameters_do_not_replace_literal_encoding_prefixes() {
        for (prefix, literal) in [
            ("L", "'a'"),
            ("u", "'a'"),
            ("U", "'a'"),
            ("L", "\"text\""),
            ("u", "\"text\""),
            ("U", "\"text\""),
            ("u8", "\"text\""),
        ] {
            let source =
                format!("#define APPLY({prefix}) ({prefix}{literal} + {prefix})\nAPPLY(7)\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(&source);
            assert_eq!(expanded.source().trim(), format!("({prefix}{literal} + 7)"));
        }
    }

    #[test]
    fn macro_literal_prefix_requires_adjacency_to_quote() {
        let sources = BTreeMap::from([("main.c", "#define VALUE(L) L 'a'\nVALUE(-)\n")]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert_eq!(expanded.source().trim(), "- 'a'");
    }

    #[test]
    fn macro_wide_character_literal_does_not_become_negation() {
        let sources = BTreeMap::from([(
            "main.c",
            "#define VALUE(L) L'a'\nint value(void) { return VALUE(-); }\n",
        )]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert_eq!(expanded.source().trim(), "int value(void) { return L'a'; }");
    }

    #[test]
    fn function_macro_invocations_allow_whitespace_and_comments() {
        for separator in [
            "",
            " ",
            "\t",
            " \t ",
            "/**/",
            " /* (ignored) */ ",
            "/**//**/",
        ] {
            let source =
                format!("#define ID(x) (x)\nint value(void) {{ return ID{separator}(1); }}\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(&source);
            assert_eq!(expanded.source().trim(), "int value(void) { return (1); }");
        }
    }

    #[test]
    fn function_macro_names_without_an_open_parenthesis_are_preserved() {
        for usage in ["ID", "ID + 1", "ID /* comment */ + 1", "ID // (1)"] {
            let source = format!("#define ID(x) (x)\n{usage}\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(&source);
            assert_eq!(expanded.source().trim(), usage);
        }
    }

    #[test]
    fn function_macro_arguments_preserve_adjacent_token_boundaries() {
        for (replacement, argument, expected) in [
            ("+x", "+n", "+ +n"),
            ("-x", "-n", "- -n"),
            ("x+2", "n+", "n+ +2"),
            ("x-2", "n-", "n- -2"),
            ("8/x", "*p", "8/ *p"),
            ("x/2", "n/", "n/ /2"),
            ("x.0", "1", "1 .0"),
        ] {
            let source = format!("#define APPLY(x) {replacement}\nAPPLY({argument})\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(&source);
            assert_eq!(expanded.source().trim(), expected, "{source}");
        }
    }

    #[test]
    fn macro_argument_does_not_turn_unary_plus_into_increment() {
        let sources = BTreeMap::from([(
            "main.c",
            "#define PLUS(x) +x\nint value(void) { int n = 1; return PLUS(+n); }\n",
        )]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert_eq!(
            expanded.source().trim(),
            "int value(void) { int n = 1; return + +n; }"
        );
    }

    #[test]
    fn function_macro_parameters_do_not_replace_parts_of_numbers() {
        for (parameter, number) in [
            ("x1", "0x1"),
            ("U", "1U"),
            ("LL", "1LL"),
            ("e3", "1e3"),
            ("e", "1e+3"),
            ("f", ".5f"),
            ("x1p2", "0x1p2"),
            ("p", "0x1p+2"),
        ] {
            let source = format!(
                "#define VALUE({parameter}) {number}\n#define ADD({parameter}) ({number} + {parameter})\nVALUE(0)\nADD(2)\n"
            );
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(number);
            assert_eq!(
                expanded.source().trim(),
                format!("{number}\n({number} + 2)")
            );
        }
    }

    #[test]
    fn hexadecimal_macro_literal_keeps_its_value() {
        let sources = BTreeMap::from([(
            "main.c",
            "#define VALUE(x1) 0x1\nint value(void) { return VALUE(0); }\n",
        )]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert_eq!(expanded.source().trim(), "int value(void) { return 0x1; }");
    }

    #[test]
    fn function_macro_replacements_preserve_hashes_inside_literals() {
        let source = r##"#define HASH(value) "#"
#define COMMENT(value) value /* # is only a comment */
int32 run() { return HASH(1); }
int32 keep(int32 value) { return COMMENT(value); }
"##;
        let expanded = expand_includes("main.c", &BTreeMap::from([("main.c", source)])).unwrap();
        assert!(expanded.source().contains("return \"#\";"));
        assert!(expanded.source().contains("return value;"));
    }

    #[test]
    fn one_parameter_function_macros_expand_across_headers_and_nested_calls() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#include "macros.h"
int32 run(int32 value) { return APPLY(INCREMENT(value)); }
int32 nested(int32 value) { return TWICE(INCREMENT((value + value))); }
int32 preserved(int32 value) { /* APPLY(value) */ return value; }
"##,
            ),
            (
                "macros.h",
                r##"#ifndef MACROS_H
#define MACROS_H
#define INCREMENT(value) ((value) + 1)
#define TWICE(value) ((value) + (value))
#define APPLY(value) TWICE(value)
#endif
"##,
            ),
        ]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(
            expanded
                .source()
                .contains("int32 run(int32 value) { return ((((value) + 1)) + (((value) + 1))); }")
        );
        assert!(expanded.source().contains(
            "int32 nested(int32 value) { return (((((value + value)) + 1)) + ((((value + value)) + 1))); }"
        ));
        assert!(
            expanded
                .source()
                .contains("int32 preserved(int32 value) { /* APPLY(value) */ return value; }")
        );
        assert!(!expanded.source().contains("INCREMENT("));
        assert!(!expanded.source().contains("TWICE("));
        assert!(!expanded.source().contains("return APPLY("));
        assert!(expanded.dependencies().contains("macros.h"));
    }

    #[test]
    fn expanded_line_map_attributes_expanded_lines_to_bundle_files() {
        let sources = BTreeMap::from([
            (
                "main.c",
                "#include \"helper.h\"\nint32 run() { return 1; }\n",
            ),
            (
                "helper.h",
                "#ifndef HELPER_H\n#define HELPER_H\nint32 helper();\n#endif\n",
            ),
        ]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        let map = expanded.line_map();
        assert_eq!(
            map.lookup(crate::source::SourcePosition::new(3, 1))
                .to_string(),
            "helper.h:3"
        );
        assert_eq!(
            map.lookup(crate::source::SourcePosition::new(5, 1))
                .to_string(),
            "main.c:2"
        );
        // Removed directives keep their expanded position.
        assert_eq!(
            map.lookup(crate::source::SourcePosition::new(1, 1))
                .to_string(),
            "line 1, column 1"
        );
    }

    #[test]
    fn multi_parameter_function_macros_expand_across_headers_and_nested_calls() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#include "macros.h"
int32 run(int32 value) { return WRAP(value, ADD(2, 3)); }
int32 nested(int32 value) { return ADD((value + value), SUM3(1, 2, 3)); }
int32 three() { return SUM3(1, 2, 3); }
"##,
            ),
            (
                "macros.h",
                r##"#ifndef MACROS_H
#define MACROS_H
#define ADD(left, right) ((left) + (right))
#define SUM3(first, second, third) ((first) + (second) + (third))
#define WRAP(left, right) ADD(left, right)
#endif
"##,
            ),
        ]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(
            expanded
                .source()
                .contains("int32 three() { return ((1) + (2) + (3)); }")
        );
        assert!(expanded.source().contains("(value + value)"));
        assert!(expanded.source().contains("(2) + (3)"));
        assert!(!expanded.source().contains("ADD("));
        assert!(!expanded.source().contains("SUM3("));
        assert!(!expanded.source().contains("WRAP("));
        assert!(expanded.dependencies().contains("macros.h"));
    }

    #[test]
    fn multi_parameter_function_macro_invocations_report_arity_errors() {
        let too_few = BTreeMap::from([(
            "main.c",
            "#define ADD(left, right) (left + right)\nint32 run() { return ADD(1); }\n",
        )]);
        let error = expand_includes("main.c", &too_few).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("macro `ADD` expects exactly 2 non-empty arguments")
        );

        let empty = BTreeMap::from([(
            "main.c",
            "#define ADD(left, right) (left + right)\nint32 run() { return ADD(1, ); }\n",
        )]);
        let error = expand_includes("main.c", &empty).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("macro `ADD` expects exactly 2 non-empty arguments")
        );
    }

    #[test]
    fn function_macro_invocations_report_arity_and_recursion_errors() {
        let too_many = BTreeMap::from([(
            "main.c",
            "#define WRAP(value) (value)\nint32 run() { return WRAP(1, 2); }\n",
        )]);
        let error = expand_includes("main.c", &too_many).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("macro `WRAP` expects exactly one non-empty argument")
        );

        let recursive = BTreeMap::from([(
            "main.c",
            "#define LOOP(value) LOOP(value)\nint32 run() { return LOOP(1); }\n",
        )]);
        let error = expand_includes("main.c", &recursive).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("recursive macro expansion involving `LOOP`")
        );
    }

    #[test]
    fn undefines_remove_macros_and_allow_later_redefinition() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#define FEATURE 0
#undef FEATURE
#ifdef FEATURE
int32 wrong(void) { return 0; }
#else
#define FEATURE 1
#if FEATURE
#include "config.h"
#endif
#endif
int32 run(void) { return VALUE; }
"##,
            ),
            ("config.h", "#define VALUE 4\n"),
        ]);
        assert_eq!(
            local_include_paths("main.c", sources["main.c"]).unwrap(),
            ["config.h"]
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 run(void) { return 4; }"));
        assert!(!expanded.source().contains("wrong(void)"));

        let malformed = local_include_paths("main.c", "#undef\n").unwrap_err();
        assert!(
            malformed
                .to_string()
                .contains("malformed macro undefinition")
        );
    }

    #[test]
    fn undefining_a_header_guard_allows_a_later_include() {
        let sources = BTreeMap::from([
            (
                "main.c",
                "#include \"guard.h\"\n#undef GUARD_H\n#include \"guard.h\"\n",
            ),
            (
                "guard.h",
                "#ifndef GUARD_H\n#define GUARD_H\ntypedef int32 shared_t;\n#endif\n",
            ),
        ]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert_eq!(
            expanded.source().matches("typedef int32 shared_t;").count(),
            2
        );
    }

    #[test]
    fn bounded_conditionals_select_active_branches_and_ignore_inactive_includes() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#define FEATURE 1
#if 0
#include "missing.h"
#include <stdio.h>
#else
#ifdef FEATURE
#include "config.h"
#else
int32 wrong(void) { return 0; }
#endif
#endif
#if FEATURE
int32 run(void) { return VALUE; }
#else
int32 wrong_again(void) { return 0; }
#endif
"##,
            ),
            ("config.h", "#define VALUE 4\n"),
        ]);
        assert_eq!(
            local_include_paths("main.c", sources["main.c"]).unwrap(),
            ["config.h"]
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 run(void) { return 4; }"));
        assert!(!expanded.source().contains("wrong(void)"));
        assert!(!expanded.source().contains("wrong_again(void)"));
        assert!(!expanded.source().contains("missing.h"));
        assert!(!expanded.source().contains("stdio.h"));
    }

    #[test]
    fn bounded_conditional_chains_select_the_first_true_branch() {
        let sources = BTreeMap::from([(
            "main.c",
            r##"#define FEATURE 0
#if FEATURE
int32 wrong_feature(void) { return 0; }
#elif 0
int32 wrong_literal(void) { return 0; }
#elif 1
int32 run(void) { return 7; }
#elif defined(SKIPPED)
#include "missing.h"
#else
int32 wrong_else(void) { return 0; }
#endif
"##,
        )]);
        assert!(
            local_include_paths("main.c", sources["main.c"])
                .unwrap()
                .is_empty()
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 run(void) { return 7; }"));
        assert!(!expanded.source().contains("wrong_feature"));
        assert!(!expanded.source().contains("wrong_literal"));
        assert!(!expanded.source().contains("wrong_else"));
        assert!(!expanded.source().contains("missing.h"));
    }

    #[test]
    fn defined_conditions_follow_macro_state() {
        let sources = BTreeMap::from([(
            "main.c",
            r##"#define FEATURE 0
#if defined(FEATURE)
int32 defined_branch(void) { return 1; }
#else
int32 wrong_defined_branch(void) { return 0; }
#endif
#undef FEATURE
#if !defined(FEATURE)
int32 not_defined_branch(void) { return 2; }
#else
int32 wrong_not_defined_branch(void) { return 0; }
#endif
"##,
        )]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 defined_branch(void)"));
        assert!(expanded.source().contains("int32 not_defined_branch(void)"));
        assert!(!expanded.source().contains("wrong_defined_branch"));
        assert!(!expanded.source().contains("wrong_not_defined_branch"));
    }

    #[test]
    fn conditions_refuse_standard_macros_that_click_leaves_out() {
        let expand = |source: &str| {
            expand_includes("main.c", &BTreeMap::from([("main.c", source)]))
                .map(|expanded| expanded.source().to_string())
                .map_err(|error| error.to_string())
        };
        for (header, name) in [
            ("stdint.h", "INT32_C"),
            ("inttypes.h", "UINT64_C"),
            ("inttypes.h", "PRIuLEAST16"),
            ("stdbool.h", "bool"),
            ("limits.h", "PATH_MAX"),
            ("unistd.h", "_SC_NPROCESSORS_ONLN"),
            ("unistd.h", "NULL"),
            ("errno.h", "EACCES"),
        ] {
            let test = format!("#ifdef {name}\nint yes;\n#else\nint no;\n#endif\n");
            // Without the header the name is undefined in C too.
            assert!(expand(&test).expect(name).contains("int no;"));
            for test in [
                test,
                format!("#ifndef {name}\n#define {name} 1\n#endif\n"),
                format!("#if {name}\n#endif\n"),
                format!("#if 1 && !defined({name})\n#endif\n"),
                format!("#if {name} == 0\n#endif\n"),
            ] {
                let error = expand(&format!("#include <{header}>\n{test}")).unwrap_err();
                assert!(
                    error.contains(&format!("cannot test the standard macro `{name}`"))
                        && error.contains(&format!("<{header}>")),
                    "{test}: {error}"
                );
            }
            // The program's own definition answers the test.
            let own =
                format!("#define {name} 1\n#include <{header}>\n#ifdef {name}\nint yes;\n#endif\n");
            assert!(expand(&own).expect(name).contains("int yes;"));
        }
        for name in ["__STDC__", "__STDC_VERSION__", "__LINE__"] {
            let error = expand(&format!("#ifdef {name}\n#endif\n")).unwrap_err();
            assert!(
                error.contains(&format!("standard macro `{name}`")),
                "{error}"
            );
        }
        // Click defines these, the compiler does not, or they are not standard.
        let answered = expand(
            "#include <stdlib.h>\n#include <unistd.h>\n#include <stdlib.h>\n#include <limits.h>\n#include <stdint.h>\n\
             #if !defined(NULL) || !defined(INT_MAX) || !defined(STDIN_FILENO)\nint wrong;\n#endif\n\
             #if defined(__cplusplus) || defined(__STDC_NO_ATOMICS__) || defined(__GNUC__) || defined(INT32_LIMIT)\nint wrong;\n#endif\n\
             #if 0 && defined(INT32_MAX)\nint wrong;\n#endif\n",
        )
        .expect("answered conditions");
        assert!(!answered.contains("wrong"), "{answered}");
        // Their values do not depend on the C library, so Click has them.
        let valued = expand(
            "#include <inttypes.h>\n#include <stdbool.h>\n#include <limits.h>\n\
             #ifndef INT32_MAX\n#define INT32_MAX 7\n#endif\n\
             #if defined(true) && defined(_POSIX_PATH_MAX)\nint x = INT32_MAX;\n#endif\n",
        )
        .expect("valued macros");
        assert!(valued.contains("int x = (2147483647);"), "{valued}");
    }

    #[test]
    fn boolean_conditions_respect_precedence_and_short_circuit_includes() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#define FEATURE 1
#define DISABLED 0
#if defined(FEATURE) && FEATURE
#include "config.h"
#else
#include "missing.h"
#endif
#if !defined(MISSING) || DISABLED
int32 fallback(void) { return 5; }
#endif
#if (defined(FEATURE) && !defined(MISSING)) || DISABLED
int32 grouped(void) { return 6; }
#endif
#if 1 || 1 && 0
int32 precedence(void) { return 7; }
#else
int32 wrong_precedence(void) { return 0; }
#endif
#if 0 && defined(UNKNOWN)
#include "missing_again.h"
#endif
"##,
            ),
            ("config.h", "#define VALUE 4\n"),
        ]);
        assert_eq!(
            local_include_paths("main.c", sources["main.c"]).unwrap(),
            ["config.h"]
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 fallback(void)"));
        assert!(expanded.source().contains("int32 grouped(void)"));
        assert!(expanded.source().contains("int32 precedence(void)"));
        assert!(!expanded.source().contains("wrong_precedence"));
        assert!(!expanded.source().contains("missing.h"));
        assert!(!expanded.source().contains("missing_again.h"));
    }

    #[test]
    fn equality_conditions_compare_literal_macros_and_short_circuit_includes() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#define FEATURE 1
#define DISABLED 0
#define HEX_FEATURE 0x01
#define NUL '\0'
#if FEATURE == 1
#include "config.h"
#else
#include "missing.h"
#endif
#if DISABLED != 1
int32 run(void) { return VALUE; }
#else
int32 wrong(void) { return 0; }
#endif
#if DISABLED == 1
int32 wrong_elif(void) { return 0; }
#elif FEATURE != 0
int32 elif_comparison(void) { return 8; }
#else
int32 wrong_elif_else(void) { return 0; }
#endif
#if HEX_FEATURE == 1 && NUL == 0
int32 literal_forms(void) { return VALUE; }
#endif
#if 0 == 1 || FEATURE != 0
int32 boolean_comparison(void) { return 7; }
#endif
"##,
            ),
            ("config.h", "#define VALUE 4\n"),
        ]);
        assert_eq!(
            local_include_paths("main.c", sources["main.c"]).unwrap(),
            ["config.h"]
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 run(void) { return 4; }"));
        assert!(
            expanded
                .source()
                .contains("int32 elif_comparison(void) { return 8; }")
        );
        assert!(
            expanded
                .source()
                .contains("int32 literal_forms(void) { return 4; }")
        );
        assert!(
            expanded
                .source()
                .contains("int32 boolean_comparison(void) { return 7; }")
        );
        assert!(!expanded.source().contains("wrong(void)"));
        assert!(!expanded.source().contains("wrong_elif"));
        assert!(!expanded.source().contains("missing.h"));
    }

    #[test]
    fn defined_conditions_accept_bounded_whitespace_and_elif_forms() {
        let sources = BTreeMap::from([(
            "main.c",
            r##"#if 0
int32 wrong(void) { return 0; }
#elif ! defined (MISSING) /* explanatory comment */
int32 run(void) { return 3; }
#endif
"##,
        )]);
        assert!(
            local_include_paths("main.c", sources["main.c"])
                .unwrap()
                .is_empty()
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int32 run(void) { return 3; }"));
        assert!(!expanded.source().contains("wrong(void)"));
    }

    #[test]
    fn conditional_comments_are_whitespace_between_tokens() {
        for condition in [
            "1 /* enabled */ && !0",
            "/* leading */ 1",
            "1/**//**/&&/**/!/**/0",
            "(/**/1/**/) /* operator */ == /**/ 1",
            "defined/**/(/**/FEATURE/**/)",
            "defined/**/FEATURE && !defined/**/MISSING",
            "1 /* && 0 */ // || 0",
            "'/' == '/' && '*' == '*'",
        ] {
            let source = format!(
                "#define FEATURE 1\n#if 0\nint wrong_if;\n#elif {condition}\nint selected;\n#else\nint wrong_else;\n#endif\n"
            );
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(condition);
            assert!(expanded.source().contains("int selected;"), "{condition}");
            assert!(!expanded.source().contains("int wrong_"), "{condition}");
        }
    }

    #[test]
    fn conditional_comments_do_not_join_tokens_or_hide_missing_operands() {
        for condition in [
            "1/**/1",
            "1 &/**/& 1",
            "defined(FEA/**/TURE)",
            "1 && // missing operand",
            "1 && /**/",
            "1 /* unterminated",
        ] {
            let source = format!("#if {condition}\nint selected;\n#endif\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            assert!(expand_includes("main.c", &sources).is_err(), "{condition}");
        }
    }

    #[test]
    fn defined_operands_accept_both_c_forms_and_whitespace() {
        for condition in [
            "defined(FEATURE)",
            "defined( FEATURE )",
            "defined \t( \tFEATURE\t )",
            "defined FEATURE",
            "defined\tFEATURE",
            "!defined MISSING",
            "defined FEATURE && !defined MISSING",
            "defined MISSING || defined FEATURE",
            "(defined FEATURE)",
            "defined FEATURE == 1",
            "defined FEATURE != defined MISSING",
        ] {
            let source = format!(
                "#define FEATURE 1\n#if {condition}\nint selected;\n#else\nint wrong;\n#endif\n"
            );
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(condition);
            assert!(expanded.source().contains("int selected;"), "{condition}");
            assert!(!expanded.source().contains("int wrong;"), "{condition}");
        }
    }

    #[test]
    fn defined_operands_require_one_identifier_and_balanced_parentheses() {
        for condition in [
            "defined",
            "defined()",
            "defined( FEATURE",
            "defined FEATURE)",
            "defined 1",
            "defined(1)",
            "defined FEATURE EXTRA",
            "defined(FEATURE EXTRA)",
        ] {
            let source = format!("#if {condition}\nint selected;\n#endif\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let error = expand_includes("main.c", &sources).expect_err(condition);
            assert!(
                error
                    .to_string()
                    .contains("unsupported conditional expression"),
                "{condition}: {error}"
            );
        }
    }

    #[test]
    fn directives_accept_adjacent_punctuation() {
        let sources = BTreeMap::from([
            (
                "main.c",
                r##"#include"config.h"
#include<stdint.h>
#if(0)
int wrong_if;
#elif(1)
int selected_elif;
#else
int wrong_else;
#endif
#if!defined(MISSING)
int selected_not;
#endif
#if(1)
int selected_if;
#endif
"##,
            ),
            ("config.h", "int included;\n"),
        ]);
        assert_eq!(
            local_include_paths("main.c", sources["main.c"]).unwrap(),
            ["config.h"]
        );
        let expanded = expand_includes("main.c", &sources).unwrap();
        for declaration in ["included", "selected_elif", "selected_not", "selected_if"] {
            assert!(expanded.source().contains(&format!("int {declaration};")));
        }
        assert!(!expanded.source().contains("wrong_"));
    }

    #[test]
    fn directive_keywords_require_identifier_boundaries() {
        for keyword in [
            "include", "ifndef", "ifdef", "if", "elif", "define", "undef",
        ] {
            for suffix in ["X", "1", "_"] {
                let source = format!("#{keyword}{suffix} 1\n");
                let sources = BTreeMap::from([("main.c", source.as_str())]);
                let error = expand_includes("main.c", &sources).expect_err(&source);
                assert!(
                    error
                        .to_string()
                        .contains("unsupported preprocessor directive"),
                    "{source}: {error}"
                );
            }
        }
    }

    #[test]
    fn conditional_long_long_suffix_letters_must_match_case() {
        for digits in ["1", "01", "0x1"] {
            for suffix in [
                "lL", "Ll", "ulL", "uLl", "UlL", "ULl", "lLu", "lLU", "Llu", "LlU",
            ] {
                let source = format!("#if {digits}{suffix} == 1\nint selected;\n#endif\n");
                let sources = BTreeMap::from([("main.c", source.as_str())]);
                let error = expand_includes("main.c", &sources).expect_err(&source);
                assert!(
                    error
                        .to_string()
                        .contains("unsupported conditional expression"),
                    "{error}"
                );
            }
            for suffix in [
                "", "u", "U", "l", "L", "ll", "LL", "ul", "uL", "Ul", "UL", "lu", "lU", "Lu", "LU",
                "ull", "uLL", "Ull", "ULL", "llu", "llU", "LLu", "LLU",
            ] {
                let source = format!(
                    "#if {digits}{suffix} == 1\nint selected;\n#else\nint wrong;\n#endif\n"
                );
                let sources = BTreeMap::from([("main.c", source.as_str())]);
                let expanded = expand_includes("main.c", &sources).expect(&source);
                assert!(expanded.source().contains("int selected;"), "{source}");
                assert!(!expanded.source().contains("int wrong;"), "{source}");
            }
        }
    }

    #[test]
    fn conditionals_require_balanced_structure_and_supported_active_conditions() {
        let cases = [
            ("#else\n", "unmatched `#else`"),
            ("#elif 1\n", "unmatched `#elif`"),
            ("#if 1\n#else\n#else\n#endif\n", "multiple `#else`"),
            ("#if 0\n#else\n#elif 1\n#endif\n", "`#elif` after `#else`"),
            ("#if 1\n", "unterminated conditional"),
            (
                "#if FEATURE + 1 == 2\n#endif\n",
                "unsupported conditional expression `#if FEATURE + 1 == 2`",
            ),
        ];
        for (source, expected) in cases {
            let error = local_include_paths("main.c", source).unwrap_err();
            assert!(error.to_string().contains(expected), "{error}");
        }
    }

    #[test]
    fn malformed_header_guards_are_rejected_but_arbitrary_conditionals_remain_unsupported() {
        let mismatched = BTreeMap::from([(
            "bad.h",
            "#ifndef BAD_H\n#define OTHER_H\ntypedef int32 value_t;\n#endif\n",
        )]);
        let error = local_include_paths("bad.h", mismatched["bad.h"]).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("only whole-header guards are supported")
        );

        let conditional = BTreeMap::from([("bad.h", "#if BAD_H + 1 == 2\n#endif\n")]);
        let error = local_include_paths("bad.h", conditional["bad.h"]).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("unsupported conditional expression `#if BAD_H + 1 == 2`")
        );
    }

    #[test]
    fn include_expansion_reports_missing_headers_and_cycles() {
        let missing = BTreeMap::from([("main.c", "#include \"missing.h\"\n")]);
        let error = expand_includes("main.c", &missing).unwrap_err();
        assert!(error.to_string().contains("cannot resolve local include"));

        let cycle = BTreeMap::from([
            ("main.c", "#include \"a.h\"\n"),
            ("a.h", "#include \"b.h\"\n"),
            ("b.h", "#include \"a.h\"\n"),
        ]);
        let error = expand_includes("main.c", &cycle).unwrap_err();
        assert!(error.to_string().contains("include cycle"));
    }

    /// `??/` continues the comment over the assignment in standard C only.
    #[test]
    fn trigraphs_are_refused() {
        for (line, source) in [
            (1, "int n = 7; // why??/\nint m = 5;\n"),
            (2, "int n;\nchar *s = \"???!\";\n"),
        ] {
            let error = local_include_paths("main.c", source).unwrap_err();
            assert!(
                error
                    .to_string()
                    .starts_with(&format!("main.c:{line}: the trigraph `??"))
            );
        }
        let accepted = "char *s = \"why?? é??é\"; // ok??\nint m = s ? 1 : 2;\n";
        assert!(local_include_paths("main.c", accepted).unwrap().is_empty());
    }

    #[test]
    fn unsupported_preprocessor_directives_are_rejected() {
        let cases = [(
            "#include <ctype.h>\n",
            "system header `<ctype.h>` is not supported",
        )];
        for (source, expected) in cases {
            let error = local_include_paths("main.c", source).unwrap_err();
            assert!(error.to_string().contains(expected));
        }
    }

    #[test]
    fn comments_do_not_turn_text_into_preprocessor_directives() {
        let source = "/*\n#include \"missing.h\"\n*/\n// #include \"missing.h\"\n";
        assert!(local_include_paths("main.c", source).unwrap().is_empty());
    }

    /// A comment may open after other text on its line, and hides the lines up
    /// to its end.
    #[test]
    fn a_comment_opened_after_text_hides_directives() {
        for (opening, hides) in [
            ("int x; /* text", true),
            ("#define A 1 /* text", true),
            ("int x; /* closed */ /* text", true),
            ("int x; /* closed */", false),
            ("int x; // /* text", false),
            ("char *s = \"/* text\";", false),
            ("char *s = \"\\\"/* text\";", false),
        ] {
            let source = format!("{opening}\n#include \"missing.h\"\n/* */\n");
            // A comment that continues a replacement may itself be refused.
            if let Ok(paths) = local_include_paths("main.c", &source) {
                assert_eq!(paths.is_empty(), hides, "{source}");
            }
        }
        let source = "int a; /*\n#if 0\n*/\nint b;\n/*\n#endif\n*/\n";
        let sources = BTreeMap::from([("main.c", source)]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        assert!(expanded.source().contains("int b;"));
    }

    /// GCC and Clang splice a line whose backslash is followed by white space.
    #[test]
    fn a_line_splice_allows_white_space_after_its_backslash() {
        for ending in ["\\", "\\ ", "\\ \t", "\\\r", "\\ \r"] {
            let source = format!("#define A 1 {ending}\n+ 2\nA\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(&source);
            assert_eq!(
                expanded.source().split_whitespace().collect::<Vec<_>>(),
                ["1", "+", "2"]
            );
        }
    }

    /// C finds an invocation's `(` after the end of a replacement, on a later
    /// line or in another file. Leaving the name there would call a function.
    #[test]
    fn an_invocation_that_leaves_its_text_is_refused() {
        for usage in [
            "#define NAME F\nNAME(1)",
            "#define NAME F\nNAME /* c */ (1)",
            "#define NAME F\n#define OUTER NAME\nOUTER(1)",
            "#define ID(x) x\nID(F)(1)",
            "F\n(1)",
            "F // comment\n\n/* comment */ (1)",
            "F\n#define A 1\n(1)",
            "F\n#include \"arguments.h\"",
            "#include \"name.h\"\n(1)",
        ] {
            let source = format!("#define F(x) (x)\n{usage}\n");
            let sources = BTreeMap::from([
                ("main.c", source.as_str()),
                ("arguments.h", "(1)\n"),
                ("name.h", "F\n"),
            ]);
            let error = expand_includes("main.c", &sources).expect_err(&source);
            assert!(error.to_string().contains("macro `F`"), "{error}");
        }
        for (usage, expected) in [
            ("#define NAME F\nNAME + 1", "F + 1"),
            ("#define ID(x) x(1)\nID(F)", "(1)"),
            ("F\n+ (1)", "F + (1)"),
            ("#define ID(x) x\nID(F(1))(2)", "(1)(2)"),
        ] {
            let source = format!("#define F(x) (x)\n{usage}\n");
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            let expanded = expand_includes("main.c", &sources).expect(&source);
            let words = expanded.source().split_whitespace().collect::<Vec<_>>();
            assert_eq!(words.join(" "), expected, "{source}");
        }
    }

    /// A name kept because its own macro was being replaced stays kept when
    /// the replacement it was passed to is scanned again.
    #[test]
    fn a_kept_macro_name_is_not_replaced_through_an_argument() {
        let expand = |usage: &str| {
            let source = format!(
                "#define x x + 1\n#define SAME SAME\n#define ID(a) (a)\n#define F(a) F\n{usage}\n"
            );
            let sources = BTreeMap::from([("main.c", source.as_str())]);
            expand_includes("main.c", &sources).map(|expanded| expanded.source().trim().to_owned())
        };
        assert_eq!(expand("(x)").unwrap(), "(x + 1)");
        assert_eq!(expand("ID(SAME)").unwrap(), "(SAME)");
        for usage in ["ID(x)", "ID(ID(x))", "ID(F(1))"] {
            let error = expand(usage).expect_err(usage);
            assert!(error.to_string().contains("self-referential"), "{error}");
        }
    }

    #[test]
    fn a_header_guard_expands_to_nothing() {
        let sources = BTreeMap::from([(
            "main.c",
            "#ifndef GUARD\n#define GUARD\nint a GUARD = 1;\n#endif\n",
        )]);
        let expanded = expand_includes("main.c", &sources).unwrap();
        let words = expanded.source().split_whitespace().collect::<Vec<_>>();
        assert_eq!(words, ["int", "a", "=", "1;"]);
    }
}
