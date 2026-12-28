//! The Stilt names of what a header declares (c.header-names): C's words in the case that Stilt
//! gives each kind of name, and a `_` after a name that is taken.

use std::collections::HashSet;

/// `name` in snake case, for a function, a parameter or a field.
pub(super) fn snake(name: &str) -> String {
    divided(name).to_ascii_lowercase()
}

/// `name` in capitals, for a constant.
pub(super) fn capitals(name: &str) -> String {
    divided(name).to_ascii_uppercase()
}

/// `name` in camel case, for a type.
pub(super) fn camel(name: &str) -> String {
    let mut camel = String::new();
    for word in divided(name).split('_').filter(|w| !w.is_empty()) {
        let first = word.find(|c: char| c.is_ascii_alphabetic());
        for (at, c) in word.char_indices() {
            camel.push(if Some(at) == first {
                c.to_ascii_uppercase()
            } else {
                c.to_ascii_lowercase()
            });
        }
    }
    // No name starts with a digit.
    if camel.starts_with(|c: char| c.is_ascii_digit()) {
        camel.insert(0, '_');
    }
    camel
}

/// Whether `name` holds a letter, without which it has no case (lexical.case).
pub(super) fn has_letter(name: &str) -> bool {
    name.contains(|c: char| c.is_ascii_alphabetic())
}

/// `name` with a `_` before each word that starts without one.
fn divided(name: &str) -> String {
    let bytes = name.as_bytes();
    let has_small = bytes.iter().any(u8::is_ascii_lowercase);
    let small = |at: usize| bytes.get(at).is_some_and(u8::is_ascii_lowercase);
    let digit = |at: usize| bytes.get(at).is_some_and(u8::is_ascii_digit);
    let starts = |at: usize| {
        let ends_a_run = bytes[at - 1].is_ascii_uppercase() && small(at + 1) && !digit(at + 2);
        bytes[at].is_ascii_uppercase() && (small(at - 1) || digit(at - 1) || ends_a_run)
    };
    let mut divided = String::new();
    for (at, c) in name.char_indices() {
        if has_small && at > 0 && starts(at) {
            divided.push('_');
        }
        divided.push(c);
    }
    divided
}

/// The names of one scope that are taken.
#[derive(Clone, Debug, Default)]
pub(super) struct Taken(HashSet<String>);

impl Taken {
    /// A scope in which `names` are taken.
    pub(super) fn new(names: impl IntoIterator<Item = String>) -> Self {
        Self(names.into_iter().collect())
    }

    /// `name`, or `name` with the `_`s after it that make it free, which it then takes.
    pub(super) fn take(&mut self, mut name: String) -> String {
        while stilt_syntax::is_keyword(&name)
            || stilt_syntax::is_primitive(&name)
            || self.0.contains(&name)
        {
            name.push('_');
        }
        self.0.insert(name.clone());
        name
    }
}

#[cfg(test)]
mod tests {
    use super::{Taken, camel, capitals, snake};

    /// The names of c.header-names, and one for each part of its rule.
    #[test]
    fn a_name_is_divided_into_words() {
        for (c, stilt) in [
            ("XML_ParserCreateNS", "xml_parser_create_ns"),
            ("XOpenDisplay", "x_open_display"),
            ("getIPv6", "get_ipv6"),
            ("SDL_Init", "sdl_init"),
            ("BZ2_bzCompress", "bz2_bz_compress"),
            ("SSLv23_method", "sslv23_method"),
            ("XIfEvent", "x_if_event"),
            ("LLVMInt32TypeKind", "llvm_int32_type_kind"),
            ("zlibVersion", "zlib_version"),
            ("sqlite3_open_v2", "sqlite3_open_v2"),
            ("_exit", "_exit"),
            ("_XFlush", "_x_flush"),
            ("a__b_", "a__b_"),
            ("RC4", "rc4"),
            ("SHA1HASH", "sha1hash"),
        ] {
            assert_eq!(snake(c), stilt, "{c}");
        }
        for (c, stilt) in [
            ("gz_header", "GzHeader"),
            ("sqlite3_stmt", "Sqlite3Stmt"),
            ("XML_ParserStruct", "XmlParserStruct"),
            ("CURLMsg", "CurlMsg"),
            ("CURL", "Curl"),
            ("__sFILE", "SFile"),
            ("tm", "Tm"),
            ("_3ds", "_3Ds"),
        ] {
            assert_eq!(camel(c), stilt, "{c}");
        }
        for (c, stilt) in [
            ("Z_OK", "Z_OK"),
            ("CURL_SSLVERSION_TLSv1_2", "CURL_SSLVERSION_TLSV1_2"),
            ("VK_FORMAT_R8G8B8_UNORM", "VK_FORMAT_R8G8B8_UNORM"),
            ("kCFNumberIntType", "K_CF_NUMBER_INT_TYPE"),
            ("_CLOCK_REALTIME", "_CLOCK_REALTIME"),
        ] {
            assert_eq!(capitals(c), stilt, "{c}");
        }
    }

    #[test]
    fn a_name_that_is_taken_ends_with_an_underscore() {
        let mut taken = Taken::new(["c".to_owned()]);
        for (name, given) in [
            ("type", "type_"),
            ("str", "str_"),
            ("c", "c_"),
            ("x", "x"),
            ("x", "x_"),
            ("x", "x__"),
        ] {
            assert_eq!(taken.take(name.to_owned()), given);
        }
    }
}
