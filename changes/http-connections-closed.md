kind: fix

`http.send`, `http.get` and `http.post` close their connection when writing the request or reading the response raises, and `http.serve_one` and `http.serve` close theirs when an answer can't be written. Each such failure used to keep a connection open until the program ended, so a server could run out of descriptors and stop answering.
