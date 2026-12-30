//! The checked dependency-closure projection of a compiler-preprocessed
//! translation unit.
//!
//! A preprocessed kernel translation unit carries thousands of header
//! declarations that the functions it defines never use. The projection
//! starts with the selected function definitions in the unit's own source
//! file (all by default) and any explicitly selected header functions. It transitively
//! keeps every file-scope declaration that defines a name they mention.
//! Everything kept is parsed and lowered as usual. An unsupported construct
//! inside the closure is still rejected with its original location. Declarations outside the closure are not parsed and
//! nothing is claimed about them.
//!
//! The projection is deliberately narrow. It works on file-scope items: a
//! declaration ending at a file-scope `;`, or a function definition ending
//! at its body's closing brace. An item is kept when it defines a name a
//! kept item mentions, with one exception: an exact `extern typeof(f) f;`
//! redeclaration, which repeats `f`'s own type and adds nothing, is never
//! needed to type a use of `f`. The Linux `EXPORT_SYMBOL` macro emits one
//! per exported function. A program whose omitted items include a
//! `constructor` or `destructor` function is refused, because such a
//! function runs without being named.
//!
//! Omitted items are blanked in place, preserving every line break, so
//! physical line numbers and the compiler source map stay valid.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::source_map::CSourceMap;
use crate::source::SourcePosition;

/// The import option that selects this projection.
pub(crate) const DEPENDENCY_CLOSURE: &str = "dependency-closure";

/// The projected text and what was left out.
#[derive(Debug)]
pub(crate) struct Projection {
    pub text: String,
    /// The number of file-scope items kept and omitted.
    #[cfg_attr(not(test), allow(dead_code))]
    pub kept: usize,
    #[cfg_attr(not(test), allow(dead_code))]
    pub omitted: usize,
    /// Units of work spent, for the scaling regression: tokens scanned plus
    /// references followed.
    #[cfg_attr(not(test), allow(dead_code))]
    pub work: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Token<'a> {
    Ident(&'a str),
    String(&'a str),
    Punct(u8),
}

struct Item<'a> {
    start: usize,
    end: usize,
    /// The physical line of the item's first token.
    line: usize,
    tokens: Vec<Token<'a>>,
    /// Number of tokens before the opening brace of a function body.
    function_header: Option<usize>,
}

/// Paths are compiler line-marker names, never paths to open. Accept a
/// leading ./ from the preprocessor without conflating different directories.
fn marker_path(path: &str) -> &str {
    path.trim_start_matches("./")
}

pub(super) fn valid_function_root(root: &str) -> bool {
    let name = if let Some((path, name)) = root.split_once(':') {
        if marker_path(path).is_empty() || path.contains('*') {
            return false;
        }
        if name == "*" {
            return true;
        }
        name
    } else {
        root
    };
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// Projects `source`, the marker-free preprocessed text whose compiler
/// line markers `map` decodes, onto the dependency closure of the function
/// definitions in its primary source file and the selected included files.
/// Bare names restrict the primary roots. Qualified names add header roots.
#[cfg(test)]
pub(crate) fn project_dependency_closure(
    source: &str,
    map: &CSourceMap,
    functions: &[String],
) -> Result<Projection, String> {
    project_dependency_closure_with_options(source, map, functions, false)
}

pub(crate) fn project_dependency_closure_with_options(
    source: &str,
    map: &CSourceMap,
    functions: &[String],
    hidden_visibility: bool,
) -> Result<Projection, String> {
    let primary = map
        .primary_file()
        .ok_or("the preprocessed translation unit names no primary source file")?;
    let (items, mut work) = file_scope_items(source)?;

    // Which items define each name. Struct, union, and enum tags have their
    // own namespace.
    let mut definers: HashMap<(bool, &str), Vec<usize>> = HashMap::new();
    let mut defined_by_item = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let defined = defined_names(&item.tokens);
        if !is_typeof_redeclaration(&item.tokens) {
            for key in &defined {
                definers.entry(*key).or_default().push(index);
            }
        }
        defined_by_item.push(defined);
    }

    let mut kept = vec![false; items.len()];
    let mut worklist = Vec::new();
    let mut requested = HashSet::new();
    let mut headers = HashMap::<&str, HashSet<&str>>::new();
    for root in functions {
        if let Some((path, name)) = root.split_once(':') {
            let path = marker_path(path);
            if path == marker_path(primary) {
                return Err(format!(
                    "use a bare function name for the primary file `{primary}`"
                ));
            }
            let names = headers.entry(path).or_default();
            if !names.insert(name) || (names.len() > 1 && names.contains("*")) {
                return Err(format!("overlapping function roots for header `{path}`"));
            }
        } else {
            requested.insert(root.as_str());
        }
    }
    let mut found = HashSet::new();
    let mut header_roots = HashSet::new();
    for (index, item) in items.iter().enumerate() {
        let Some(header_len) = item.function_header else {
            continue;
        };
        let Some(origin) = origin_file(map, item.line) else {
            continue;
        };
        let (file, roots) = if origin == primary {
            (primary, &requested)
        } else if let Some((&path, names)) = headers.get_key_value(marker_path(&origin)) {
            (path, names)
        } else {
            continue;
        };
        if roots.contains("*") {
            found.insert((file, "*"));
        } else if !roots.is_empty() {
            // Match declarators in the function header. Parameter names, tags,
            // and the identifiers declared or used in its body are ineligible.
            let header = &item.tokens[..header_len];
            work += header.len();
            let mut names = BTreeSet::new();
            declarator_names(header, |name| {
                names.insert(name);
            });
            let mut names = names.into_iter();
            let Some(name) = names.next() else {
                continue;
            };
            if names.next().is_some() || !roots.contains(name) {
                continue;
            }
            if !found.insert((file, name)) {
                return Err(format!(
                    "function root `{name}` has more than one definition in `{file}`"
                ));
            }
        }
        if file != primary {
            header_roots.insert(index);
        }
        kept[index] = true;
        worklist.push(index);
    }
    for name in functions {
        let (file, symbol) = name
            .split_once(':')
            .map_or((primary, name.as_str()), |(path, name)| {
                (marker_path(path), name)
            });
        if !found.contains(&(file, symbol)) {
            return Err(format!(
                "function root `{name}` has no recognized definition in `{file}`"
            ));
        }
    }
    if worklist.is_empty() {
        return Err(format!(
            "the dependency-closure projection found no function definition in `{primary}`"
        ));
    }
    let mut followed: BTreeSet<(bool, &str)> = BTreeSet::new();
    while let Some(index) = worklist.pop() {
        for key in referenced_names(&items[index].tokens) {
            work += 1;
            // A selected definition can depend on its own redeclarations for
            // attributes or linkage, even if its body never calls itself.
            if (requested.is_empty()
                && !header_roots.contains(&index)
                && defined_by_item[index].contains(&key))
                || !followed.insert(key)
            {
                continue;
            }
            for &definer in definers.get(&key).map(Vec::as_slice).unwrap_or(&[]) {
                if !kept[definer] {
                    kept[definer] = true;
                    worklist.push(definer);
                }
            }
        }
    }

    // The omitted items the compiler still emits: functions that are not
    // inline, and what those and object initializers mention.
    let mut emitted = vec![false; items.len()];
    for (index, item) in items.iter().enumerate() {
        work += item.tokens.len();
        emitted[index] = !kept[index]
            && match item.function_header {
                Some(header) => !is_unemitted_inline(&item.tokens[..header]),
                None => {
                    !is_file_scope_asm(&item.tokens) && item.tokens.contains(&Token::Punct(b'='))
                }
            };
        if emitted[index] {
            worklist.push(index);
        }
    }
    let mut reached = HashSet::new();
    while let Some(index) = worklist.pop() {
        for key in referenced_names(&items[index].tokens) {
            work += 1;
            if !reached.insert(key) {
                continue;
            }
            for &definer in definers.get(&key).map(Vec::as_slice).unwrap_or(&[]) {
                if !kept[definer] && !emitted[definer] {
                    emitted[definer] = true;
                    worklist.push(definer);
                }
            }
        }
    }
    let is_used =
        |name: &str| followed.contains(&(false, name)) && definers.contains_key(&(false, name));

    let mut text = String::with_capacity(source.len());
    let mut cursor = 0;
    let mut omitted = 0;
    for (index, item) in items.iter().enumerate() {
        if !requested.is_empty() {
            // File-scope assembly and asm labels can bind symbols through
            // strings. The name index cannot represent those links.
            let header_len = item.function_header.unwrap_or(item.tokens.len());
            let header = &item.tokens[..header_len];
            work += header.len();
            if let Some(asm) = header
                .iter()
                .position(|token| matches!(token, Token::Ident("asm" | "__asm__" | "__asm")))
            {
                let isolated_alias = !kept[index]
                    && item.function_header.is_none()
                    && !item.tokens.contains(&Token::Punct(b'='))
                    && unused_asm_label(header, asm, &followed);
                if !isolated_alias {
                    return Err(format!(
                        "{}: function-root projection does not support file-scope assembly or asm labels that may bind a retained symbol",
                        map.lookup(SourcePosition::new(item.line, 1))
                    ));
                }
            }
            if hidden_visibility
                && kept[index]
                && !matches!(header.first(), Some(Token::Ident("typedef" | "static")))
                && !header.windows(6).any(|tokens| {
                    matches!(
                        tokens,
                        [
                            Token::Ident("__attribute__"),
                            Token::Punct(b'('),
                            Token::Punct(b'('),
                            Token::Ident("visibility" | "__visibility__"),
                            Token::Punct(b'('),
                            Token::String("default"),
                        ]
                    )
                })
            {
                return Err(format!(
                    "{}: a retained declaration under `-fvisibility=hidden` needs explicit default visibility",
                    map.lookup(SourcePosition::new(item.line, 1))
                ));
            }
        }
        if kept[index] {
            continue;
        }
        if let Some(name) = item.tokens.iter().find_map(|token| match token {
            Token::Ident(
                name @ ("constructor" | "__constructor__" | "destructor" | "__destructor__"),
            ) => Some(*name),
            _ => None,
        }) {
            return Err(format!(
                "{}: a declaration outside the dependency closure has the `{name}` attribute, which runs it without being named; the projection cannot omit it",
                map.lookup(SourcePosition::new(item.line, 1))
            ));
        }
        let runs = emitted[index] || is_file_scope_asm(&item.tokens);
        if let Some((at, cause)) = item.tokens.iter().enumerate().find_map(|(at, _)| {
            rebinds_symbol(&item.tokens[at..], runs, is_used).map(|cause| (at, cause))
        }) {
            // Tokens borrow `source`, so the assembly's own line is the number
            // of lines before it, not the line its declaration starts on.
            let line = match &item.tokens[at] {
                Token::Ident(word) => {
                    let offset = word.as_ptr() as usize - source.as_ptr() as usize;
                    source[..offset].matches('\n').count() + 1
                }
                _ => item.line,
            };
            return Err(format!(
                "{}: `{}` is outside the dependency closure and may change a symbol the closure uses or run without being named, so the projection cannot omit it",
                map.lookup(SourcePosition::new(line, 1)),
                cause.trim()
            ));
        }
        omitted += 1;
        text.push_str(&source[cursor..item.start]);
        text.extend(
            source[item.start..item.end]
                .chars()
                .map(|character| if character == '\n' { '\n' } else { ' ' }),
        );
        cursor = item.end;
    }
    text.push_str(&source[cursor..]);
    Ok(Projection {
        text,
        kept: items.len() - omitted,
        omitted,
        work,
    })
}

// GNU declarator labels in native headers are commonly composed of adjacent
// string literals. Only accept a simple identifier target, and only where
// neither the declaration nor anything it can rename is needed by the proof.
fn unused_asm_label(header: &[Token<'_>], asm: usize, followed: &BTreeSet<(bool, &str)>) -> bool {
    let mut named = false;
    declarator_names(&header[..asm], |_| named = true);
    if !named || header.get(asm + 1) != Some(&Token::Punct(b'(')) {
        return false;
    }
    let mut symbol = String::new();
    for token in &header[asm + 2..] {
        match token {
            Token::String(piece)
                if piece
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_') =>
            {
                symbol.push_str(piece);
            }
            Token::Punct(b')') => {
                return symbol
                    .as_bytes()
                    .first()
                    .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
                    && !followed.contains(&(false, symbol.as_str()));
            }
            _ => return false,
        }
    }
    false
}

fn is_file_scope_asm(tokens: &[Token<'_>]) -> bool {
    tokens
        .iter()
        .find(|token| **token != Token::Ident("__extension__"))
        .is_some_and(|token| matches!(token, Token::Ident("asm" | "__asm__" | "__asm")))
}

/// Whether the compiler emits a function with this header only for a call.
fn is_unemitted_inline(header: &[Token<'_>]) -> bool {
    let has = |names: &[&str]| {
        header
            .iter()
            .any(|token| matches!(token, Token::Ident(name) if names.contains(name)))
    };
    has(&["inline", "__inline", "__inline__"])
        && has(&["static", "gnu_inline", "__gnu_inline__"])
        && !has(&["used", "__used__"])
}

/// What the assembly, asm label or section name at the start of `tokens` does
/// that could rebind a symbol the closure uses, `is_used`. Assembly the
/// compiler emits (`runs`) may hold only the statements `is_harmless` lists,
/// and must return to the section it found.
fn rebinds_symbol(
    tokens: &[Token<'_>],
    runs: bool,
    is_used: impl Fn(&str) -> bool,
) -> Option<String> {
    let [
        Token::Ident(word @ ("section" | "__section__" | "asm" | "__asm__" | "__asm")),
        rest @ ..,
    ] = tokens
    else {
        return None;
    };
    let text = rest
        .iter()
        .skip_while(|token| matches!(token, Token::Ident(_) | Token::Punct(b'(')))
        .map_while(|token| match token {
            Token::String(piece) => Some(unescaped(piece)),
            _ => None,
        })
        .collect::<String>();
    match *word {
        "section" | "__section__" => return (!is_inert_section(&text)).then_some(text),
        _ if is_used(text.trim()) => return Some(text),
        _ if !runs => return None,
        _ => {}
    }
    let mut sections = 0_i32;
    for statement in text.split(['\n', ';']) {
        let mut statement = statement.trim();
        while let Some((label, after)) = statement.split_once(':')
            && is_plain_word(label)
            && !is_used(label)
        {
            statement = after.trim();
        }
        match statement.split_whitespace().next() {
            Some(".section" | ".pushsection") => sections += 1,
            Some(".previous" | ".popsection") => sections -= 1,
            _ => {}
        }
        if !is_harmless(statement, &is_used) || !(0..=1).contains(&sections) {
            return Some(statement.to_owned());
        }
    }
    (sections != 0).then_some(text)
}

/// Whether an assembly statement without its labels can define or change no
/// symbol the closure uses, and leaves the statements after it alone: data, a
/// section change, or an instruction. The characters are listed too, since a
/// quote, comment or `=` would change how the assembler reads the text.
fn is_harmless(statement: &str, is_used: impl Fn(&str) -> bool) -> bool {
    let only = |text: &str, others: &[u8]| {
        text.bytes().all(|b| {
            b.is_ascii_alphanumeric() || b" \t_.,$%()*+-@".contains(&b) || others.contains(&b)
        })
    };
    let first = statement.split_whitespace().next().unwrap_or("");
    let rest = &statement[first.len()..];
    match first {
        ".section" | ".pushsection" => {
            let name = rest.split(',').next().unwrap_or("").trim();
            let quoted = name
                .strip_prefix('"')
                .and_then(|name| name.strip_suffix('"'));
            only(rest, b"\"")
                && rest.matches('"').count().is_multiple_of(2)
                && is_inert_section(quoted.unwrap_or(name))
        }
        ".asciz" | ".string" => {
            // Whole strings: quotes in pairs, and no escapes.
            only(rest, b"\"") && rest.matches('"').count().is_multiple_of(2)
        }
        ".type" => {
            only(rest, b"")
                && rest
                    .split_once(',')
                    .is_some_and(|(name, _)| is_plain_word(name.trim()) && !is_used(name.trim()))
        }
        "" | ".previous" | ".popsection" | ".align" | ".balign" | ".byte" | ".long" | ".quad"
        | ".globl" | ".size" => only(rest, b""),
        _ => {
            // An instruction, or the one symbol of an asm label.
            first.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && is_plain_word(first)
                && !is_used(first)
                && !rest.trim_start().starts_with(':')
                && only(rest, b"[]:")
        }
    }
}

/// Whether what a section holds is only code or data. The linker and loader
/// give other names with a leading dot a meaning: `.init_array` and `.ctors`
/// list functions to run before `main`, which nothing names. The last names are
/// the Linux kernel's.
fn is_inert_section(name: &str) -> bool {
    let is_listed = |listed: &str| {
        name.strip_prefix(listed)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    is_plain_word(name)
        && (!name.starts_with('.')
            || [
                ".text",
                ".data",
                ".rodata",
                ".bss",
                ".init.text",
                ".init.data",
                ".discard",
                ".export_symbol",
                ".smp_locks",
                ".altinstructions",
                ".altinstr_replacement",
                ".altinstr_aux",
            ]
            .into_iter()
            .any(is_listed))
}

fn is_plain_word(text: &str) -> bool {
    text.bytes()
        .all(|b| b.is_ascii_alphanumeric() || b"_.$-".contains(&b))
}

/// A C string literal's characters, without their escapes.
fn unescaped(literal: &str) -> String {
    let mut text = String::with_capacity(literal.len());
    let mut chars = literal.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            text.push(c);
            continue;
        }
        let (radix, limit) = match chars.peek() {
            Some('x') => (16, usize::MAX),
            Some('0'..='7') => (8, 3),
            _ => {
                text.push(match chars.next() {
                    Some('n' | 'r' | 'f' | 'v') => '\n',
                    Some('t') => ' ',
                    Some(other) => other,
                    None => break,
                });
                continue;
            }
        };
        if radix == 16 {
            chars.next();
        }
        let mut code = 0_u32;
        let mut digits = 0;
        while digits < limit
            && let Some(digit) = chars.peek().and_then(|c| c.to_digit(radix))
        {
            code = code.wrapping_mul(radix).wrapping_add(digit);
            digits += 1;
            chars.next();
        }
        text.push(char::from_u32(code & 0xff).unwrap_or('\u{fffd}'));
    }
    text
}

fn origin_file(map: &CSourceMap, line: usize) -> Option<String> {
    map.lookup(SourcePosition::new(line, 1))
        .origin
        .map(|origin| origin.filename.to_string())
}

/// Splits marker-free preprocessed C into file-scope items. Returns the
/// items and the number of bytes scanned.
fn file_scope_items(source: &str) -> Result<(Vec<Item<'_>>, usize), String> {
    let bytes = source.as_bytes();
    let mut items = Vec::new();
    let mut tokens = Vec::new();
    let (mut start, mut depth, mut index) = (0usize, 0usize, 0usize);
    // The current physical line, and the line of the open item's first
    // token, which is set when that token is scanned.
    let mut line = 1usize;
    let mut item_line: Option<usize> = None;
    let mut last_significant = b' ';
    let mut function_header = None;
    while index < bytes.len() {
        let byte = bytes[index];
        if byte == b'\n' {
            line += 1;
        } else if !byte.is_ascii_whitespace() && item_line.is_none() {
            item_line = Some(line);
        }
        match byte {
            b'"' | b'\'' => {
                index += 1;
                let content_start = index;
                while index < bytes.len() && bytes[index] != byte {
                    if bytes[index] == b'\\' {
                        index += 1;
                    }
                    index += 1;
                }
                if index >= bytes.len() {
                    return Err("unterminated literal in preprocessed C".into());
                }
                if byte == b'"' {
                    tokens.push(Token::String(&source[content_start..index]));
                }
                last_significant = byte;
                index += 1;
                continue;
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                let begin = index;
                while index < bytes.len()
                    && (bytes[index].is_ascii_alphanumeric() || bytes[index] == b'_')
                {
                    index += 1;
                }
                tokens.push(Token::Ident(&source[begin..index]));
                last_significant = b'a';
                continue;
            }
            b'0'..=b'9' => {
                while index < bytes.len()
                    && (bytes[index].is_ascii_alphanumeric() || matches!(bytes[index], b'.' | b'_'))
                {
                    index += 1;
                }
                last_significant = b'0';
                continue;
            }
            _ => {}
        }
        if !byte.is_ascii_whitespace() {
            tokens.push(Token::Punct(byte));
        }
        match byte {
            b'(' | b'[' => depth += 1,
            b')' | b']' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or("unbalanced brackets in preprocessed C")?
            }
            b'{' => {
                if depth == 0 {
                    function_header = (last_significant == b')').then(|| tokens.len() - 1);
                }
                depth += 1;
            }
            b'}' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or("unbalanced braces in preprocessed C")?;
                if depth == 0 && function_header.is_some() {
                    items.push(Item {
                        start,
                        end: index + 1,
                        line: item_line.take().unwrap_or(line),
                        tokens: std::mem::take(&mut tokens),
                        function_header: function_header.take(),
                    });
                    start = index + 1;
                }
            }
            b';' if depth == 0 => {
                items.push(Item {
                    start,
                    end: index + 1,
                    line: item_line.take().unwrap_or(line),
                    tokens: std::mem::take(&mut tokens),
                    function_header: None,
                });
                start = index + 1;
            }
            _ => {}
        }
        if !byte.is_ascii_whitespace() {
            last_significant = byte;
        }
        index += 1;
    }
    if depth != 0 {
        return Err("unbalanced brackets in preprocessed C".into());
    }
    if !tokens.is_empty() {
        return Err("preprocessed C ends inside a declaration".into());
    }
    Ok((items, bytes.len()))
}

fn is_keyword(name: &str) -> bool {
    matches!(
        name,
        "auto"
            | "break"
            | "case"
            | "char"
            | "const"
            | "continue"
            | "default"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "extern"
            | "float"
            | "for"
            | "goto"
            | "if"
            | "inline"
            | "int"
            | "long"
            | "register"
            | "restrict"
            | "return"
            | "short"
            | "signed"
            | "sizeof"
            | "static"
            | "struct"
            | "switch"
            | "typedef"
            | "union"
            | "unsigned"
            | "void"
            | "volatile"
            | "while"
            | "_Bool"
            | "_Static_assert"
            | "_Alignof"
            | "_Alignas"
            | "_Noreturn"
            | "_Generic"
            | "__attribute__"
            | "__inline__"
            | "__inline"
            | "__extension__"
            | "__restrict"
            | "__restrict__"
            | "__signed__"
            | "__volatile__"
            | "__const__"
            | "asm"
            | "__asm__"
            | "__asm"
            | "typeof"
            | "__typeof__"
            | "__typeof"
            | "__alignof__"
            | "__builtin_va_list"
            | "__int128"
    )
}

/// `extern typeof(f) f;`, exactly.
fn is_typeof_redeclaration(tokens: &[Token<'_>]) -> bool {
    matches!(
        tokens,
        [
            Token::Ident("extern"),
            Token::Ident("typeof" | "__typeof__"),
            Token::Punct(b'('),
            Token::Ident(inner),
            Token::Punct(b')'),
            Token::Ident(outer),
            Token::Punct(b';'),
        ] if inner == outer
    )
}

/// The names an item defines: its declarators at file scope, the tags it
/// defines or forward-declares, and its enumeration constants. The `bool`
/// is true for a tag.
fn defined_names<'a>(tokens: &[Token<'a>]) -> BTreeSet<(bool, &'a str)> {
    let mut defined = BTreeSet::new();
    // Tags: `struct X {` and the forward declaration `struct X;`.
    for window in tokens.windows(3) {
        if let [
            Token::Ident("struct" | "union" | "enum"),
            Token::Ident(tag),
            Token::Punct(next),
        ] = window
            && (*next == b'{' || (*next == b';' && tokens.len() == 3))
        {
            defined.insert((true, *tag));
        }
    }
    // Enumeration constants: the first identifier of each enumerator.
    let mut index = 0;
    while index < tokens.len() {
        if tokens[index] == Token::Ident("enum") {
            let open = tokens[index..]
                .iter()
                .position(|token| *token == Token::Punct(b'{'))
                .map(|offset| index + offset);
            if let Some(open) = open
                && tokens[index + 1..open]
                    .iter()
                    .all(|token| matches!(token, Token::Ident(_)))
            {
                let mut depth = 0usize;
                let mut expect_name = true;
                for token in &tokens[open..] {
                    match token {
                        Token::Punct(b'{' | b'(' | b'[') => depth += 1,
                        Token::Punct(b'}' | b')' | b']') => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        Token::Punct(b',') if depth == 1 => expect_name = true,
                        Token::Ident(name) if depth == 1 && expect_name => {
                            defined.insert((false, *name));
                            expect_name = false;
                        }
                        _ => {}
                    }
                }
            }
        }
        index += 1;
    }
    declarator_names(tokens, |name| {
        defined.insert((false, name));
    });
    defined
}

/// Visits the declarators at file scope: the last ordinary identifier before
/// `=`, `,`, `;`, `[`, or a parameter list, or the name in `(*name)`.
fn declarator_names<'a>(tokens: &[Token<'a>], mut found: impl FnMut(&'a str)) {
    let mut depth = 0usize;
    let mut last: Option<&'a str> = None;
    let mut index = 0;
    while index < tokens.len() {
        let token = tokens[index];
        match token {
            Token::Ident(
                "__attribute__" | "asm" | "__asm__" | "__asm" | "typeof" | "__typeof__"
                | "__typeof" | "_Alignas" | "__alignof__" | "_Static_assert",
            ) if depth == 0 => {
                index = skip_parenthesized(tokens, index + 1);
                continue;
            }
            Token::Ident(name) if depth == 0 && !is_keyword(name) => last = Some(name),
            Token::Punct(b'(') if depth == 0 => {
                if let Some(name) = last.take() {
                    // A parameter list follows the declared name.
                    found(name);
                    index = skip_parenthesized(tokens, index);
                    continue;
                }
                // `(*name)` or `(name)` names the declarator inside.
                if let [Token::Punct(b'*'), Token::Ident(name), ..]
                | [Token::Ident(name), Token::Punct(b')'), ..] = &tokens[index + 1..]
                    && !is_keyword(name)
                {
                    found(name);
                }
                index = skip_parenthesized(tokens, index);
                continue;
            }
            Token::Punct(b'{') if depth == 0 => {
                // A tag or initializer body, or a function body: nothing in
                // it is a file-scope declarator.
                index = skip_braced(tokens, index);
                continue;
            }
            Token::Punct(b'=' | b',' | b';' | b'[') if depth == 0 => {
                if let Some(name) = last.take() {
                    found(name);
                }
                if token == Token::Punct(b'=') {
                    // Skip the initializer to the next declarator.
                    while index < tokens.len()
                        && !matches!(tokens[index], Token::Punct(b',' | b';'))
                    {
                        index = match tokens[index] {
                            Token::Punct(b'(' | b'[') => skip_parenthesized(tokens, index),
                            Token::Punct(b'{') => skip_braced(tokens, index),
                            _ => index + 1,
                        };
                    }
                    continue;
                }
                if token == Token::Punct(b'[') {
                    index = skip_parenthesized(tokens, index);
                    continue;
                }
            }
            Token::Punct(b'(' | b'[') => depth += 1,
            Token::Punct(b')' | b']') => depth = depth.saturating_sub(1),
            _ => {}
        }
        index += 1;
    }
}

/// Skips a balanced `(...)` or `[...]` group starting at or after `index`.
fn skip_parenthesized(tokens: &[Token<'_>], mut index: usize) -> usize {
    while index < tokens.len() && !matches!(tokens[index], Token::Punct(b'(' | b'[')) {
        if matches!(tokens[index], Token::Punct(b';' | b',' | b'=')) {
            return index;
        }
        index += 1;
    }
    let mut depth = 0usize;
    while index < tokens.len() {
        match tokens[index] {
            Token::Punct(b'(' | b'[') => depth += 1,
            Token::Punct(b')' | b']') => {
                depth -= 1;
                if depth == 0 {
                    return index + 1;
                }
            }
            _ => {}
        }
        index += 1;
    }
    index
}

fn skip_braced(tokens: &[Token<'_>], mut index: usize) -> usize {
    let mut depth = 0usize;
    while index < tokens.len() {
        match tokens[index] {
            Token::Punct(b'{') => depth += 1,
            Token::Punct(b'}') => {
                depth -= 1;
                if depth == 0 {
                    return index + 1;
                }
            }
            _ => {}
        }
        index += 1;
    }
    index
}

/// Every name an item mentions: each ordinary identifier, and each tag
/// after `struct`, `union`, or `enum`.
fn referenced_names<'a, 'b>(tokens: &'b [Token<'a>]) -> impl Iterator<Item = (bool, &'a str)> + 'b {
    tokens
        .iter()
        .enumerate()
        .filter_map(|(index, token)| match token {
            Token::Ident(name) if !is_keyword(name) => {
                let tag = index > 0
                    && matches!(tokens[index - 1], Token::Ident("struct" | "union" | "enum"));
                Some((tag, *name))
            }
            _ => None,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(source: &str) -> Result<Projection, String> {
        let (text, map) = CSourceMap::decode(source).expect("line markers");
        project_dependency_closure(&text, &map, &[])
    }

    fn project_roots(source: &str, names: &[&str]) -> Result<Projection, String> {
        let (text, map) = CSourceMap::decode(source).expect("line markers");
        let functions = names
            .iter()
            .map(|name| (*name).to_owned())
            .collect::<Vec<_>>();
        project_dependency_closure(&text, &map, &functions)
    }

    const HEADER: &str = "# 1 \"lib/unit.c\"\n# 1 \"include/h.h\" 1\n";
    const BODY: &str = "# 2 \"lib/unit.c\" 2\n";

    #[test]
    fn keeps_what_the_unit_functions_name_and_blanks_the_rest() {
        let source = format!(
            "{HEADER}struct node {{ struct node *left; }};\nstruct unused {{ int x; }};\ntypedef unsigned long word;\nenum color {{ RED, BLACK = 2 }};\nstatic inline int helper(struct node *n) {{ return n != 0; }}\nstatic inline int stray(int x) {{ asm volatile(\"cli\"); return x; }}\nint (*callback)(int);\nextern int table[4], other;\n{BODY}int run(struct node *n, word w) {{ return helper(n) + BLACK + table[0]; }}\nextern typeof(run) run;\nasm(\".section x\\n.previous\");\n"
        );
        let projection = project(&source).expect("project");
        let kept = projection.text;
        for expected in [
            "struct node",
            "typedef unsigned long word",
            "enum color",
            "helper(struct",
            "extern int table[4], other",
            "int run(",
        ] {
            assert!(kept.contains(expected), "{expected} missing:\n{kept}");
        }
        for omitted in [
            "struct unused",
            "stray",
            "callback",
            "typeof(run)",
            ".section",
        ] {
            assert!(!kept.contains(omitted), "{omitted} kept:\n{kept}");
        }
        assert_eq!(kept.lines().count(), source.lines().count());
        assert_eq!(projection.kept, 6);
        assert_eq!(projection.omitted, 5);
    }

    #[test]
    fn omitted_assembly_that_may_rebind_a_used_symbol_is_refused() {
        let unit = |omitted: &str| {
            project_roots(
                &format!("{HEADER}int g(void);\n{BODY}int f(void) {{ return g(); }}\n{omitted}\n"),
                &["f"],
            )
        };
        // Inside a function the compiler emits.
        for assembly in [
            r".set g, k",
            r"\56set g, k",
            r"nop\n.set g, k",
            r"nop\v.set g, k",
            r"lock; .set g, k",
            r".SET g, k",
            r"g = k",
            r"g == k",
            r"g: nop",
            r"1: g: nop",
            r".weak g",
            r".macro call x\n.endm",
            r".rept 1\n.set g, k\n.endr",
            r".if 1; .set g, k; .endif",
            r#".include \"z.s\""#,
            r".org 0x100",
            r".code32",
            r".intel_syntax noprefix",
            r"/* */ .set g, k",
            r".section .data",
            r".previous",
            r".popsection; .pushsection x",
            // Calls to an indirect function run what it returns.
            r".type f, @gnu_indirect_function",
            r".type g, @object",
            // What an open comment or string swallows is not defined.
            r"nop /*",
            r#"nop\n .asciz \"x"#,
            r#".pushsection x\n.asciz \"\\\"\n.popsection"#,
            r"nop; g",
            r"g : nop",
            r"x%c0: nop",
            r"x%c0 : nop",
            r"nop # g",
            r"nop {|}",
        ] {
            let error = unit(&format!(
                "int o(void) {{\n  asm(\"{assembly}\");\n  return 0;\n}}"
            ))
            .err()
            .unwrap_or_else(|| panic!("accepted {assembly}"));
            assert!(error.starts_with("lib/unit.c:4: `"), "{assembly}: {error}");
            assert!(error.contains("may change a symbol the closure uses"));
        }
        for declaration in [
            // Adjacent literals are one string.
            r#"int o(void) { asm(".s" "et g, k"); return 0; }"#,
            // An inline function is emitted when something emitted names it.
            r#"static inline int i(void) { asm(".set g, k"); return 0; } int o(void) { return i(); }"#,
            r#"static inline int i(void) { asm(".set g, k"); return 0; } int (*p)(void) = i;"#,
            r#"static inline __attribute__((used)) int i(void) { asm(".set g, k"); return 0; }"#,
            r#"int o(void) { static int v asm("g") = 5; return v; }"#,
            r#"int o(void) { static int v asm("g ") = 5; return v; }"#,
            r#"int o(void) { static int v asm("_z\n.set g, k\n") = 5; return v; }"#,
            r#"int o __attribute__((section(".text\n.set g, k\n"))) = 1;"#,
        ] {
            assert!(unit(declaration).is_err(), "accepted {declaration}");
        }
        for accepted in [
            r#"int o(int x) { asm volatile("lock; incl %0" : "+m"(x)); return x; }"#,
            r#"int o(void) { asm("1: nop\n.pushsection x,\"a\"\n.long 1b\n.popsection"); return 0; }"#,
            r#"static inline int i(void) { asm(".set g, k"); return 0; }"#,
            r#"int n; int o(int x) { asm("movl %%gs:%[n], %[x]" : [x] "=r"(x) : [n] "m"(n)); return x; }"#,
            r#"int o(void) { asm(".type o_end, @object\no_end: nop"); return 0; }"#,
            r#"int o __attribute__((section(".init.text"))) = 1;"#,
        ] {
            let projection = unit(accepted).unwrap_or_else(|error| panic!("{accepted}: {error}"));
            assert!(!projection.text.contains("asm"), "{accepted}");
        }
    }

    #[test]
    fn an_omitted_section_that_may_run_before_main_is_refused() {
        let unit = |omitted: &str| {
            project_roots(
                &format!(
                    "{HEADER}int x;\n{BODY}int main(void) {{ return x; }}\nvoid k(void) {{ x = 2; }}\n{omitted}\n"
                ),
                &["main"],
            )
        };
        for section in [
            ".init_array",
            ".init_array.00001",
            ".preinit_array",
            ".ctors",
            ".init",
            ".fini_array",
            ".dynamic",
            ".textual",
        ] {
            for omitted in [
                format!("void (*p)(void) __attribute__((section(\"{section}\"))) = k;"),
                format!(
                    "void o(void) {{ asm(\".pushsection {section},\\\"aw\\\"\\n.quad k\\n.popsection\"); }}"
                ),
                format!(
                    "void o(void) {{ asm(\".section \\\"{section}\\\"\\n.quad k\\n.previous\"); }}"
                ),
            ] {
                let error = unit(&omitted)
                    .err()
                    .unwrap_or_else(|| panic!("accepted {omitted}"));
                assert!(error.contains("run without being named"), "{error}");
            }
        }
        for section in [
            ".data",
            ".data..percpu",
            ".init.text",
            ".discard.reachable",
            "__ex_table",
        ] {
            for omitted in [
                format!("int o __attribute__((section(\"{section}\"))) = 1;"),
                format!(
                    "void o(void) {{ asm(\".pushsection {section},\\\"a\\\"\\n.long 1\\n.popsection\"); }}"
                ),
            ] {
                unit(&omitted).unwrap_or_else(|error| panic!("{omitted}: {error}"));
            }
        }
    }

    /// glibc renames `sscanf`/`fscanf` this way across C standards.
    #[test]
    fn an_omitted_function_may_call_through_an_unused_asm_label() {
        let unit = |label: &str| {
            let source = format!(
                "{HEADER}int scan(int x) __asm__(\"\" \"{label}\");\nint g(void);\n{BODY}int f(void) {{ return g(); }}\nint o(void) {{ return scan(1); }}\n"
            );
            let (text, map) = CSourceMap::decode(&source).expect("line markers");
            project_dependency_closure_with_options(&text, &map, &["f".to_owned()], false)
        };
        let projection = unit("__isoc99_scan").expect("an unused label");
        assert!(!projection.text.contains("scan"));
        let c23 = unit("__isoc23_fscanf").expect("an unused C23 redirect label");
        assert!(!c23.text.contains("scan"));
        assert!(unit("g").is_err());
    }

    #[test]
    fn omitted_file_scope_assembly_must_leave_the_section_it_found() {
        let unit = |assembly: &str| {
            project(&format!(
                "{HEADER}int g(void);\n{BODY}int f(void) {{ return g(); }}\nasm(\"{assembly}\");\n"
            ))
        };
        for refused in [".section x", ".set g, k", "g: nop"] {
            let error = unit(refused)
                .err()
                .unwrap_or_else(|| panic!("accepted {refused}"));
            assert!(error.starts_with("lib/unit.c:3: `"), "{refused}: {error}");
        }
        // The Linux `EXPORT_SYMBOL` assembly.
        unit(r#".section \".export_symbol\",\"a\" ; __export_symbol_f: ; .asciz \"\" ; .balign 8 ; .quad f ; .previous"#)
            .expect("export assembly");
    }

    #[test]
    fn function_roots_keep_their_own_redeclarations_and_named_dependencies() {
        let source = format!(
            "{HEADER}int root(int argument) __attribute__((weak));\n{BODY}\
             int extra(void) {{ return 3; }}\n\
             int sibling(void) {{ return 4; }}\n\
             int root(int argument) {{ int local = argument; return local + extra(); }}\n\
             int second(void) {{ return 5; }}\n"
        );
        let kept = project_roots(&source, &["root", "second"]).unwrap().text;
        assert!(kept.contains("__attribute__((weak))"), "{kept}");
        assert!(kept.contains("int root(int argument) {"), "{kept}");
        assert!(kept.contains("int second(void)"), "{kept}");
        assert!(kept.contains("int extra(void)"), "{kept}");
        assert!(!kept.contains("int sibling(void)"), "{kept}");
        for unknown in ["argument", "local", "missing"] {
            let error = project_roots(&source, &["root", unknown]).unwrap_err();
            assert!(
                error.contains(&format!("function root `{unknown}`")),
                "{error}"
            );
        }
    }

    #[test]
    fn header_roots_are_additive_and_scoped_to_the_marker_file() {
        let source = format!(
            "{HEADER}static int helper(void) {{ return 1; }}\n\
             static int first(void) {{ return helper(); }}\n\
             static int second(void) {{ return 2; }}\n\
             {BODY}int run(void) {{ return 0; }}\nint extra(void) {{ return 0; }}\n"
        );
        let named = project_roots(&source, &["./include/h.h:first"])
            .unwrap()
            .text;
        for name in ["helper", "first", "run", "extra"] {
            assert!(named.contains(name), "{named}");
        }
        assert!(!named.contains("second"));
        let all = project_roots(&source, &["run", "include/h.h:*"])
            .unwrap()
            .text;
        assert!(all.contains("first") && all.contains("second") && all.contains("run"));
        assert!(!all.contains("extra"));
        for missing in ["first", "other/h.h:*", "include/h.h:run", "lib/unit.c:run"] {
            assert!(project_roots(&source, &[missing]).is_err(), "{missing}");
        }
        assert!(project_roots(&source, &["include/h.h:*", "include/h.h:first"]).is_err());
        for invalid in ["*", ":foo", "./:*", "h:", "h:1", "h:x:*", "*.h:x"] {
            assert!(!valid_function_root(invalid), "{invalid}");
        }
    }

    #[test]
    fn native_roots_check_symbol_visibility_and_omitted_asm_aliases() {
        let root = ["root".to_string()];
        let project = |source: &str| {
            let (clean, map) = CSourceMap::decode_native_roots(source).unwrap();
            project_dependency_closure_with_options(&clean, &map, &root, true)
        };
        let text = format!(
            "{HEADER}extern int alias(void) __asm__(\"\" \"external_symbol\");\n{BODY}\
             __attribute__((visibility(\"default\"))) int root(void) {{ return 42; }}\n"
        );
        let kept = project(&text).unwrap().text;
        assert!(kept.contains("int root(void)"));
        assert!(!kept.contains("extern int alias"));
        let collision = project(&text.replace("external_symbol", "root")).unwrap_err();
        assert!(
            collision.contains("may bind a retained symbol"),
            "{collision}"
        );
        let hidden =
            project(&text.replace(r#"__attribute__((visibility("default"))) "#, "")).unwrap_err();
        assert!(
            hidden.contains("needs explicit default visibility"),
            "{hidden}"
        );
    }

    #[test]
    fn function_roots_refuse_file_scope_assembly() {
        for declaration in [
            r#"__extension__ __asm__(".section x");"#,
            r#"extern int root(void) __asm__("other");"#,
            r#"int defined_alias(void) __asm__("other") { return 0; }"#,
            r#"int initialized_alias __asm__("other") = 1;"#,
        ] {
            let source = format!("{HEADER}{BODY}{declaration}\nint root(void) {{ return 1; }}\n");
            let error = project_roots(&source, &["root"]).unwrap_err();
            assert!(
                error.contains("file-scope assembly or asm labels"),
                "{declaration}: {error}"
            );
        }
    }

    #[test]
    fn a_needed_redeclaration_with_attributes_is_kept() {
        let source = format!(
            "{HEADER}int target(int x);\nint target(int x) __attribute__((weak));\n{BODY}int run(int x) {{ return target(x); }}\n"
        );
        let kept = project(&source).expect("project").text;
        assert!(kept.contains("__attribute__((weak))"), "{kept}");
    }

    #[test]
    fn an_omitted_constructor_refuses_the_projection() {
        let source = format!(
            "{HEADER}static void setup(void) __attribute__((constructor));\n{BODY}int run(int x) {{ return x; }}\n"
        );
        let error = project(&source).expect_err("constructor");
        assert!(error.contains("include/h.h:1"), "{error}");
        assert!(error.contains("`constructor`"), "{error}");
    }

    #[test]
    fn a_unit_without_function_definitions_is_refused() {
        let source = format!("{HEADER}int x;\n{BODY}extern int y;\n");
        assert!(project(&source).is_err());
    }

    #[test]
    fn projection_work_is_linear_in_the_unit() {
        let unit = |copies: usize| {
            let mut source = String::from(HEADER);
            for index in 0..copies {
                source.push_str(&format!(
                    "struct s{index} {{ int a; }};\nstatic inline int h{index}(struct s{index} *p) {{ return p->a; }}\nint unused{index}(int x);\n"
                ));
            }
            source.push_str(BODY);
            source.push_str("int run(int x) {\n");
            for index in 0..copies {
                source.push_str(&format!("x = x + h{index}(0);\n"));
            }
            source.push_str("return x; }\n");
            source
        };
        for roots in [&[][..], &["run"][..], &["include/h.h:*"][..]] {
            let work = |copies: usize| project_roots(&unit(copies), roots).expect("project").work;
            let base = work(250);
            for factor in [2, 4, 8] {
                let scaled = work(250 * factor);
                // Longer generated names make the text grow a little faster
                // than the item count; a tenth of headroom covers that.
                assert!(
                    scaled <= base * factor * 11 / 10,
                    "work {scaled} at {factor}x exceeds linear growth from {base}"
                );
            }
        }
    }
}
