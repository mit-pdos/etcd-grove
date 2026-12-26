# Review: the error of `transport.NewTimeoutTransport` can be read

**Verdict: the text survives, with one limit to write down.** I found no program that panics and has a proof from the new text together with the axioms on `p2-su-hostreq` (`c2e5b42599f`).
One Go program does break the new claim, but it must assign `net.DefaultResolver`, which no translated program can name.

Reviewed: `/shared/tmp/ps2/p2-su-peers/timeout-transport/request.md`, `Transport.lean`. Go: go1.27.3. I wrote no Lean, and did not rebuild theirs; their build log ends in success.
My programs and logs: `/shared/tmp/ps2/p2-su-audit/timeout-transport/`.

## The limit: the program's own resolver

`LocalAddr` with a host name goes to `net.DefaultResolver`. A program can give it a `Dial` that returns an error of the program's own type.
`newDNSError` (`net.go:700`) keeps that error in the chain if it says it is `context.DeadlineExceeded` or `context.Canceled`:

```go
func (e *evil) Is(t error) bool { return t == context.DeadlineExceeded }
func (e *evil) As(any) bool     { panic("evil.As") }
...
net.DefaultResolver.PreferGo = true
net.DefaultResolver.Dial = func(...) (net.Conn, error) { return nil, &evil{} }
_, err := transport.NewTimeoutTransport(transport.TLSInfo{LocalAddr: "some-name.example"}, 0, 0, 0)
errors.AsType[*fs.PathError](err)
```

    returned *net.DNSError lookup some-name.example on 127.0.0.53:53: evil
    panic: evil.As

* **The old text allows this error; the new one denies it**, so this is a real difference between the two.
* **The old text is false of a close variant too.** With an `Unwrap` that panics, `NewTimeoutTransport` itself dies (`errors.Is` inside `newDNSError`).
* **No proof reaches either.** The main tree's `net` does not name the variable. The `Net/` part lists it as skipped (`Net/Code/net.toml:108`), and goose refuses a reference to a skipped variable.

Add to the axiom's docstring:

> Assumes that the program does not change `net.DefaultResolver`. With a `Dial` of its own, the program's error can be in the chain (`net.newDNSError` keeps an error that is a context error), or panic inside
> the call. No translated program can name the variable (skipped in `Net/Code/net.toml`, absent from the main tree). A translation of it must restate this axiom.

The request's table entry for `*net.DNSError` should say "or to an error of the program's own resolver".

## Attacks and why each fails

| Attack | Why it gives no counterexample |
|---|---|
| Two callers share one error value, and one changes it | It is shared: two calls at once for one bad name returned the same `*net.DNSError`, 200 times of 200. But the text gives no ownership of the error's fields, no spec here gives a points-to of a `net.DNSError` or `net.AddrError`, and `errors.AsType` returns only the pointer |
| Change it through another spec | The `os` specs own the `*fs.PathError`s they make, each new. The error here comes from this call's own `os.ReadFile` |
| A shared package variable as the error | `x509`'s errors are `*errors.errorString`, whose field cannot be written from outside. The `syscall.Errno` in a `*fs.PathError` is a value |
| A type with `Format`, `As`, `Errors` or `Unwrap() []error`; a chain that does not end; a nil pointer in the chain | None seen, below |
| `EmptyCN` with no certificate | `os.ReadFile("")` always fails, so the code that dereferences `pem.Decode`'s block is not reached. Run |
| Other fields of `TLSInfo` (`ServerName`, `CRLFile`, `Logger`) | Not read on this path, or copied into the configuration. Run |
| `errors.Is` with a target that cannot be compared | The text says nothing of `errors.Is` |
| The transport beside an error | The text says nothing of it, and Go returns nil |

## Runs

Every error was printed with `%v %+v %#v %s %q`, logged with `zap.Error`, walked with `errors.AsType` at four types, and its methods listed by reflection.

* **Addresses:** 26 chosen ones and 1500 random ones.
* **CA files:** missing, a directory, `/proc/self/mem`, `/dev/null`, a NUL in the name, a name too long, a symlink loop.
* **Certificates:** ECDSA, RSA and Ed25519, each with all the extensions `parser.go` reads. Each was damaged at every byte in six ways and cut at every length: 11280 damaged ones, plus the cut ones.

Four chains came back, all in the request's table: `*errors.errorString`; `*fs.PathError > syscall.Errno`; `*net.AddrError`; `*net.DNSError`.
None of these types has `Format`, `As` or `Errors`.

## The Lean text

* It differs from `implSpecP` in the one disjunct only (compared by `diff`).
* `errReadable` is persistent, and that is right here: Go never writes these errors after making them.
* Its conclusion is a set of triples about the methods of the value returned by this run. It is no pure equation about a pointer, so the `crossWorld` check does not apply.
* `AsType` is promised at every pointer type. That holds because no type in the chains has an `As` method.

## Not tried

* No Lean proof of a counterexample, since the one program that panics cannot be translated.
* Resolver errors from the C library resolver, and from a server that answers with damaged packets.
* ML-DSA, X25519 and DSA keys: by reading, their errors are turned into, or are, plain `errors.New` values; I did not follow every call in `crypto`.
