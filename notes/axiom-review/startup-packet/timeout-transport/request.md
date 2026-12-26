# Request: the error of `transport.NewTimeoutTransport` can be read

A request, not approved. It is on a local branch of its own, `p2-su-transporterr/2026-12-26` (`289b51b42d8`, on `cb3c3a8eafc`), and in no other branch.
It strengthens one disjunct of the existing axiom `transport.NewTimeoutTransport.implOk`. It adds no axiom.

## The option with no trust: not small, and not without trust

I had goose translate the body and what it calls in the package (`goose/translate.diff`). It works: about 650 more lines of `Code/`.
A proof of it would still need trust:
- **Success.** The post gives `http.transportOkRaw tr`, which is opaque, and a triple of the opaque `Transport.RoundTrip.impl`. Only this axiom makes them.
  A proof would need a new axiom about net/http for a `&http.Transport{...}`. That trades one axiom for another.
- **`RegisterProtocol`**, called twice for `unix` and `unixs`. It panics on a scheme registered twice. net/http is names-only here.
- **Errors.** `net.ResolveTCPAddr`, `tlsutil.NewCertPool` and `NewCert`, `x509.ParseCertificate`, `pem.Decode`.

So I took the second option.

## Go

`client/pkg/transport/timeout_transport.go:27`:

```go
func NewTimeoutTransport(info TLSInfo, dialtimeoutd, rdtimeoutd, wtimeoutd time.Duration) (*http.Transport, error) {
	tr, err := NewTransport(info, dialtimeoutd)
	if err != nil {
		return nil, err
	}
	...
```

`NewTransport` (`transport.go:27`) returns the error of `info.ClientConfig()` or of `net.ResolveTCPAddr("tcp", info.LocalAddr+":0")`.

## Text

Old (`transport.NewTimeoutTransport.implSpecP`, `DefsP.lean`): for every `info` with no certificate and no key (`tlsEmpty info`),

```lean
{{ isPkgInit pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
  (App (App (App (App (Val impl) (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
{{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
    ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      (□ ∀ H : http.HttpNet GF, http.transportRtOkP Q H rtImpl tr) ∗ http.transportOkP Q tr }}
```

New (`implSpecRd`): the same, with `errReadable err` in place of `⌜err ≠ GoInterface.nil⌝`. Premise and success are unchanged.

`errReadable err` (`Spec/errors/ErrReadable.lean`): `err` is not nil; `Error()` returns; its type has no `Format` and no `Errors() []error`;
`errors.AsType` at a pointer type returns on it.

## Reason

The error goes up from `rafthttp`'s transport through `NewServer` and `StartEtcd` to etcd's main. Main searches it for a `*DiscoveryError` and logs it with
`zap.Error`. Both need `errReadable`. The present text says only that the error is not nil, so nothing can be done with it.
It is the hypothesis `timeoutTransport` of `MainLaws` (`transport.NewTimeoutTransport.specReadable`).

The member's own `TLSInfo` is zero, and then no error is possible. A text saying so would be another claim, about `ClientConfig` and the resolver.
The text here is the weaker way to what main needs.

## Is the new text derivable from the old?

No. The old text allows an error whose `Error()` panics. The new text gives the old (`tr_old_of_new`).

## Evidence

Which errors there are, with no certificate and no key:

| Cause | Chain of types |
|---|---|
| `TrustedCAFile` missing or a directory; `EmptyCN` (it reads the file `""`) | `*fs.PathError`, `syscall.Errno` |
| `TrustedCAFile` not a certificate | `*errors.errorString`. `crypto/x509/parser.go` of go1.27.3 has no `%w` and no call of `asn1.Unmarshal`; I did not read every function it calls |
| `LocalAddr` wrong | `*net.AddrError`, or `*net.DNSError`, which can unwrap to a context's error (by reading), or to an error of the program's own resolver ("Reviewed") |

`TestErrors` (`go/transport_test.go`, `go.log`) makes these errors, and tries 20000 damaged certificates, of which 16284 are refused. For every error of every chain it checks that
`Error()` returns, that the type has no `Format`, `Errors` or `As`, that it unwraps to at most one error, and that the chain ends. All pass.
The types seen are those of the table, but for the one marked "by reading".

Stronger texts that are false. Each program panics.

| Variant | Program | Output |
|---|---|---|
| no error with no certificate | `TrustedCAFile: "/none"` | `claim: no error with no certificate: open /none: ...` |
| the error is a `*fs.PathError` | `LocalAddr: "1:2:3"` | `interface conversion: error is *net.AddrError, not *fs.PathError` |
| any `TLSInfo` | a certificate, `AllowedCN` and `Logger: &zap.Logger{}` | nil pointer dereference |
| the transport is usable beside an error | `tr.CloseIdleConnections()` | nil pointer dereference |

## Attack (the `axiom` skill's method)

I looked for a program that panics and has a proof from the new text. I found none. These are the author's attempts; the review tried more.

- **Break the error, then read it.** `errors.As(err, &pe); pe.Err = nil; err.Error()` panics in Go. Not provable: `errReadable` gives no ownership of the
  error's fields, so the write has no proof.
- **Print it** (`%v`, `%+v`, `zap.Error`). These call `Error()`, or `Format` and `Errors`, which no type in the table has.
- **`errors.Is` with a target that cannot be compared.** The text gives nothing for `errors.Is`.
- **A certificate given in `info`.** Excluded by the premise, as before.
- **The transport after an error.** The text says nothing of it then.

## Our law from the new text

- `specReadable_of_new` (`Transport.lean`) proves `transport.NewTimeoutTransport.specReadable`, which is `MainLaws.timeoutTransport`.
- `tr_witness`: the success branch is met by the model that the present axiom's witness uses.
- `tr_err_witness`: the error branch is met by a body that returns any readable error.
- All use only Lean's three axioms (`b4.log`).

## Trust rows, measured

Full builds pass at `cb3c3a8eafc` and on the branch. One name moves: `transport.NewTimeoutTransport.implOk`, 1973988325234862850 to 11819376972816485452.
It moves in `etc/tcb-baseline.txt` and in ten collections: `etcd-all-single-process`, `etcd-dist`, `etcd-robust`, `etcd-robust-stage1`,
`k8s-all-single-process`, `k8s-dist`, `k8s-robust`, `putget-dist`, `robust-scaffold`, `server`. No row comes or goes. The branch's baselines are not
updated (at `cb3c3a8eafc` this row is already out of date). The other gates say what they say at the base.

## What the text can reach

The body is opaque, so the check has no calls to follow, and `etc/pin-check.py` has the base's 6 new findings and no other. With witnesses
ignored (`--no-witness`) it lists four methods, all called through the error interface: `Error`, `Unwrap`, `Is` and `As`. The old text has the first three, for
`RoundTrip`'s errors; `As` is new. The text names no
type of error, so no unpinned method of a particular type is assumed safe. With the witness, which returns no error, these are settled.

Of the types that Go returns here, `*fs.PathError`, `syscall.Errno`, `*errors.errorString` and `context`'s have their `Error` (and `Unwrap`, `Is`)
translated. The methods of `*net.DNSError` and `*net.AddrError` are not: for these two the text is all that is known of them, from the Go source and the runs.

## Statements that change

| Name | Change |
|---|---|
| `transport.NewTimeoutTransport.implOk` (axiom) | over `implSpecRd`, not `implSpecP` |
| `transport.NewTimeoutTransport.implOkP` | new theorem: `implSpecP`, from the axiom. `implOk_lit` and `bootstrap.rtQ_lit` take it |
| `transport.NewTimeoutTransport.implOk_witness` | over `implSpecRd`; the same proof |
| `transport.NewTimeoutTransport.wp_proofReadable` | new theorem: `specReadable`, the hypothesis of `MainLaws`. No result uses it yet |

`implSpecP`, `bootstrap.rtQ` and the four interim bootstrap axioms do not change.

## Reviewed

`/shared/tmp/ps2/p2-su-audit/review-timeout-transport.md`: no counterexample, no change of the statement. The reviewer is another agent of the same team, not an outsider.

The reviewer found one Go program that breaks the claim: it gives `net.DefaultResolver` a `Dial` of its own, whose error says that it is a context's error and
has an `As` that panics. The axiom's docstring now says that it assumes no program does this. No translated program can: I searched the whole tree for the name.
- In `Net/Code/` and `KvRaft/Code/` it is only in `net.toml`'s list of skipped variables and in the generated note on them. goose refuses a reference to a skipped variable.
- `Code/`, `GeneratedProof/` and the pinned Perennial do not name it.
- `TrustedCode/.../pkg/v3/netutil.lean` names it in a comment: the real function behind that trusted body reads it. It does not set it.

## Files

Measurements: `../axrows/` (`base.log`, `transporterr.log`).
`Transport.lean`, `go/`, `go.log`, `goose/translate.diff`, `goose.log`, `b4.log`.
