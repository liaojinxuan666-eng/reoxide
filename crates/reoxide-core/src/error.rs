use std::fmt;

#[derive(Debug, Clone)]
pub enum Error {
    InvalidFormat(String),
    UnsupportedArch(String),
    OutOfBounds { offset: usize, len: usize },
    DecodeError { addr: u64, message: String },
    AnalysisError(String),
    Io(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::InvalidFormat(msg) => write!(f, "invalid binary format: {msg}"),
            Error::UnsupportedArch(msg) => write!(f, "unsupported architecture: {msg}"),
            Error::OutOfBounds { offset, len } => {
                write!(f, "unexpected end of data at offset {offset:#x} (len {len:#x})")
            }
            Error::DecodeError { addr, message } => {
                write!(f, "decode error at {addr:#x}: {message}")
            }
            Error::AnalysisError(msg) => write!(f, "analysis error: {msg}"),
            Error::Io(msg) => write!(f, "I/O error: {msg}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<std::io::Error> for Error {
    fn from(err: std::io::Error) -> Self {
        Error::Io(err.to_string())
    }
}

pub type Result<T> = std::result::Result<T, Error>;
