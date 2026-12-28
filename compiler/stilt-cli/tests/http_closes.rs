//! `std.http` closes a connection that fails (std.http-client and std.http-server). The peers are
//! the test's own, since a conformance test can't run a client and a server at once (`http.rs`).
//! The program may open 64 descriptors and meets 200 or 300 connections that fail, so it couldn't
//! go on if each kept its own. A message that `std.http` refuses to write is such a failure, and
//! none of it is sent (std.http-messages).

#![cfg(unix)]

mod common;

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

use common::{file, stdout};

/// `stilt run` on the program at `path`, which may open 64 descriptors.
fn with_64_descriptors(path: &Path) -> Command {
    let mut command = Command::new("sh");
    command
        .args(["-c", "ulimit -n 64 && exec \"$0\" run \"$1\""])
        .arg(env!("CARGO_BIN_EXE_stilt"))
        .arg(path);
    command
}

/// Answers every connection on a thread, until the test ends: a `GET` with a line that begins no
/// response, and anything else by closing the connection before the request is read whole. A client
/// that leaves without a request is no `GET` either.
fn garbled_server() -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").expect("a port on 127.0.0.1");
    let port = listener.local_addr().expect("an address").port();
    thread::spawn(move || {
        for stream in listener.incoming() {
            let mut reader = BufReader::new(stream.expect("a connection"));
            let mut line = String::new();
            reader.read_line(&mut line).expect("the request line");
            if !line.starts_with("GET ") {
                continue;
            }
            while line != "\r\n" {
                line.clear();
                reader.read_line(&mut line).expect("a line");
            }
            (reader.get_mut().write_all(b"garbled\r\n")).expect("the answer is written");
        }
    });
    port
}

#[test]
fn send_closes_a_connection_that_fails() {
    let port = garbled_server();
    let source = format!(
        "use std.http\n\nfn main() / io {{\n  let url = \"http://127.0.0.1:{port}/\"\n  \
         let long = \"x\".repeat(8000000)\n  var garbled = 0\n  var cut = 0\n  \
         var refused = 0\n  for _ in 0..100 {{\n    \
         match Result.of(|| try http.get(url)) {{ Err(http.Message(\"status line\")) => \
         {{ garbled += 1 }}, other => print(\"{{other}}\") }}\n    \
         match Result.of(|| try http.post(url, \"text/plain\", long)) {{ Err(_) => \
         {{ cut += 1 }}, other => print(\"{{other}}\") }}\n    \
         match Result.of(|| try http.get(\"{{url}}a b\")) {{ Err(http.Message(\"request line\")) => \
         {{ refused += 1 }}, other => print(\"{{other}}\") }}\n  }}\n  \
         print(\"{{garbled}} {{cut}} {{refused}}\")\n}}\n"
    );
    let output = with_64_descriptors(&file("http_closes", "send", &source))
        .output()
        .expect("stilt runs");
    assert_eq!(stdout(&output), "100 100 100\n");
}

#[test]
fn serve_closes_a_connection_that_fails() {
    let source = "use std.http\nuse std.io\nuse std.net\n\nfn main() / {io, raise<io.IoError>} {\n  \
                  var listener = try net.listen(\"127.0.0.1\", 0)\n  print(\"{listener.port()}\")\n  \
                  let long = \"x\".repeat(8000000)\n  \
                  http.serve(inout listener, |r| http.Response.new(200, if r.target == \"/long\" \
                  { long } else { \"short\" }).with_header(\"X-Path\", if r.target == \"/split\" \
                  { \"/\\r\\nX-Admin: yes\" } else { r.target }))\n}\n";
    let mut child = with_64_descriptors(&file("http_closes", "serve", source))
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("stilt runs");
    let mut out = BufReader::new(child.stdout.take().expect("a pipe"));
    let mut port = String::new();
    out.read_line(&mut port).expect("the port");
    let port: u16 = port.trim().parse().expect("a port");
    let ask = |target: &str| {
        let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("the server listens");
        (stream.set_read_timeout(Some(Duration::from_secs(20)))).expect("a timeout is set");
        write!(stream, "GET {target} HTTP/1.1\r\n\r\n").expect("the request is written");
        stream
    };
    // Each client leaves once the answer has begun, so that the rest of it can't be written.
    for _ in 0..100 {
        (ask("/long").read_exact(&mut [0])).expect("the answer begins");
        let mut split = String::new();
        (ask("/split").read_to_string(&mut split)).expect("the connection is closed");
        assert_eq!(split, "");
    }
    let mut response = String::new();
    (ask("/").read_to_string(&mut response)).expect("the server still answers");
    assert!(response.ends_with("\r\n\r\nshort"), "{response}");
    let _ = child.kill();
    let _ = child.wait();
}
