// Package srvbodytypes (notes/axiom-review/savedbfrom-copyreads.md, F0): the dynamic types of the
// request bodies go1.27.3's server hands a handler (HTTP/1.0, HTTP/1.1, HTTP/2 over TLS and h2c), the
// evidence of http.bodyStream's copyReadsOnly clause: none but http.NoBody has WriteTo, none has
// SyscallConn or is an *io.LimitedReader, and NoBody yields no byte.
package srvbodytypes
