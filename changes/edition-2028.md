kind: language
rfc: 0005

Edition 2028 is the first new edition of the language. In a package whose `stilt.toml` names it, seven methods of the library have names that say what they do: `Map.extend` is `merge`, `str.find`, `rfind` and `count` are `index_of`, `last_index_of` and `count_of`, `List.remove` is `remove_at`, and `set_timeout` of a stream or a socket is `set_timeout_ms`. The old names are errors there, whose fixes write the new ones. A package of edition 2027 keeps them and may write the new names too, so nothing breaks until its author moves it.
