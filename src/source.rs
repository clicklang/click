//! Source-file positions shared by Surface Click and program languages.

use std::{
    fmt, fs,
    path::Path,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

/// Borrows owned `(name, source)` pairs as the `&str` pairs the verification
/// entry points accept.
pub fn source_refs(sources: &[(String, String)]) -> Vec<(&str, &str)> {
    sources
        .iter()
        .map(|(name, source)| (name.as_str(), source.as_str()))
        .collect()
}

/// Bound the constructor depth introduced by one byte string token.
pub const BYTE_STRING_MAX_BYTES: usize = 64;

/// Spell a byte sequence as a Click byte string, including the delimiters.
pub fn click_byte_string(bytes: &[u8]) -> String {
    let mut literal = String::from("b\"");
    literal.extend(
        bytes
            .iter()
            .copied()
            .flat_map(std::ascii::escape_default)
            .map(char::from),
    );
    literal.push('"');
    literal
}

/// The compiler source location associated with an imported physical line.
///
/// Preprocessed output does not preserve a meaningful macro-expanded column,
/// so imports retain the original file and line only.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct SourceOrigin {
    pub filename: Arc<str>,
    pub line: usize,
}

/// The file that holds an extracted source, such as an mdtest holding a
/// fenced ```c block, and the lines of that file before the source's first
/// line. Diagnostics use it to name the line a person edits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceContainer {
    pub filename: Arc<str>,
    pub line_offset: usize,
}

impl SourceContainer {
    pub fn new(filename: impl Into<Arc<str>>, line_offset: usize) -> Self {
        Self {
            filename: filename.into(),
            line_offset,
        }
    }

    /// The container location of one-based `line` of the extracted source.
    pub fn origin(&self, line: usize) -> SourceOrigin {
        SourceOrigin {
            filename: self.filename.clone(),
            line: line + self.line_offset,
        }
    }
}

/// A one-based line and column in a source file.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct SourcePosition {
    pub line: usize,
    pub column: usize,
    pub origin: Option<Arc<SourceOrigin>>,
}

impl SourcePosition {
    pub fn new(line: usize, column: usize) -> Self {
        Self {
            line,
            column,
            origin: None,
        }
    }

    pub fn with_origin(
        line: usize,
        column: usize,
        filename: Arc<str>,
        original_line: usize,
    ) -> Self {
        Self {
            line,
            column,
            origin: Some(Arc::new(SourceOrigin {
                filename,
                line: original_line,
            })),
        }
    }
}

impl fmt::Display for SourcePosition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.origin {
            Some(origin) => write!(f, "{}:{}", origin.filename, origin.line),
            None => write!(f, "line {}, column {}", self.line, self.column),
        }
    }
}

/// The position of one character at a time, front to back, without a table
/// of every character's position: a scanner that asks only at token starts
/// pays for the characters it passes, not for a position object each.
pub struct SourcePositionCursor<'a> {
    container: Option<&'a SourceContainer>,
    line: usize,
    column: usize,
    origin: Option<Arc<SourceOrigin>>,
}

impl<'a> SourcePositionCursor<'a> {
    pub fn new(container: Option<&'a SourceContainer>) -> Self {
        Self {
            container,
            line: 1,
            column: 1,
            origin: container.map(|container| Arc::new(container.origin(1))),
        }
    }

    /// The position of the current character.
    pub fn position(&self) -> SourcePosition {
        SourcePosition {
            line: self.line,
            column: self.column,
            origin: self.origin.clone(),
        }
    }

    /// Moves past the current character, `ch`.
    pub fn advance(&mut self, ch: char) {
        if ch == '\n' {
            self.line += 1;
            self.column = 1;
            self.origin = self
                .container
                .map(|container| Arc::new(container.origin(self.line)));
        } else {
            self.column += 1;
        }
    }
}

/// The directory that holds `path`, which is `.` for a bare relative file name.
///
/// `Path::parent` returns an empty path for `a.click`, and an empty path names
/// no directory: it cannot be canonicalized, joined as a project root, or
/// handed to `git -C`. Every sidecar-relative lookup goes through here so a
/// bare name and `./a.click` select the same directory.
pub fn containing_directory(path: &Path) -> &Path {
    path.parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

/// Replaces `path` with `bytes` so readers see the old file or the new one,
/// never a partial write: the bytes go to a fresh temporary file beside it,
/// are synced, and are renamed over it. Creates the parent directory.
pub fn write_file_atomically(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let parent = containing_directory(path);
    fs::create_dir_all(parent)
        .map_err(|error| format!("create directory `{}`: {error}", parent.display()))?;
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let temporary = parent.join(format!(
        ".{name}.tmp-{}-{}-{nanos}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let result = (|| {
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)
            .map_err(|error| format!("create `{}`: {error}", temporary.display()))?;
        file.write_all(bytes)
            .and_then(|()| file.sync_all())
            .map_err(|error| format!("write `{}`: {error}", temporary.display()))?;
        fs::rename(&temporary, path)
            .map_err(|error| format!("replace `{}`: {error}", path.display()))
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}
