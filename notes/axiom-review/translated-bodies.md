# Axioms about functions with translated bodies

The audit itself (memory footprints and stuck arguments) is on branch `p2-b2/2026-12-23`, in this file. This branch holds only the
section below; on a merge, append it to that version.

## Interface `==` (Perennial #764)

2026-12-23, `p2-perennial-764/2026-12-23`, Perennial `bb63cbb4a`. Since #764, `==` on two interfaces of the same dynamic type is
stuck in the model when that type is not comparable (a slice, map or function, or a struct or array holding one), as Go panics. An
axiom about a translated body that can reach such a comparison would promise a return where the body is stuck.

**Result: none found.** No axiom of `etc/tcb-baseline.txt` that has a translated body allows two interfaces of an equal, uncomparable
type to be compared. Counted as pairs of an axiom and a place that compares two interfaces:

| Class | Pairs |
|---|---|
| 1. The statement excludes an uncomparable type | 12 |
| 2. The statement does not, but the operands' types are always comparable | 31 |
| 3. Not excluded and reachable | 0 |

**How known.** "Lean": checked by the kernel in [InterfaceEqComparable.lean](translated-bodies/InterfaceEqComparable.lean) (output
beside it). Everything else is read: from the Lean statements, the translated bodies and the Go source, with a script that searched the
translated text. The script is not a proof, and no axiom was proved.

### Safe in the model, left out

`go_eq_interface` (`Perennial/Golang/Defn/Interface.lean`) gives `true` for two nils, and `false` for nil against non-nil or for two
different types, without the check. So a comparison is also safe when one side is known to have a comparable type: for equal types, so
does the other. That covers every comparison reached with `io.EOF`, `io.ErrUnexpectedEOF`, `context.Canceled`, `&cancelCtxKey`,
`errConnClosing`, `errHeaderListTooLarge`, `errTooLarge`, `ErrAbortHandler`, bbolt's errors and `discardLogger` (pointers),
`context.DeadlineExceeded` (an empty struct), `syscall.Errno`, `strconv`'s errors and zap's `CheckWriteAction` (integers). Lean: any
pointer type, `deadlineExceededError` and `syscall.Errno` are comparable.

### Class 1: excluded by the statement

| Axiom | Comparison | An uncomparable type there | Go | Excluded by |
|---|---|---|---|---|
| `grpc.Server.Serve` | the map `s.lis`, keyed by the listener: `models/grpc/server.go:885,889,891` | a listener that is a struct holding a slice | **does not panic**: grpc-go's key is a new `*listenSocket` (`server.go:926,936`), which the model drops | `grpcServeTok`: the listener is a `*TCPListener`. Lean: `serve_listener_ptr` |
| `grpc.ClientConn.Invoke`, `NewStream` | `Address.Equal`: `a.Metadata == o.Metadata`, `resolver/resolver.go:134` | `Metadata` a slice, reported twice | `Address.Equal` panics, as does grpc-go's own comparison (`clientconn.go:1008`) | `grpcAddrIn`, in the resolver's contract: `Metadata` is nil. Lean |
| the same two | `Attributes.Equal` and its maps keyed by `any`: `attributes/attributes.go:105,114,165,171` | a key or value that is a slice | panics | `grpcAddrIn`: both attribute lists are nil, so `Equal` returns first. Lean for the nils |
| the same two | `Attributes.Value`: `attributes.go:77` | a key of the type looked up | panics | the same; the key looked up is a string type |
| `context.WithValue.wp_core` | `c.key == key`: `context.go:770` (`valueCtx.Value`) and `:780` (`value`) | `struct{ a any }` holding a slice: `WithValue`'s own check accepts the type | panics | the key is of one of five empty struct types; the key looked up is that key or of another type. Lean: the five are comparable |
| `rafthttp.netErrNotRemoved_okP` | `errors.Is`: `wrap.go:47,56` | an error of the target's type | none | the target is a `*errorString` |
| `leasehttp.transportErr_notLeaseNotFoundP` | the same | the same | none | `errVarCell`: `ErrLeaseNotFound` is a `*errorString` |
| `transportErrEtcdTree_okP` | the same | the same | none | the target is an `EtcdError`, two comparable fields (Lean: `etcdError_checkComparable`, `Proof/errors/EtcdErrorCmp.lean`) |

Pairs: 1 + 2 + 2 + 2 + 2 + 1 + 1 + 1.

### Class 2: not excluded, always comparable

| Comparison | Axioms | Why the types are comparable |
|---|---|---|
| `errors.Is`, `wrap.go:47,56` | `Serve`, `Invoke`, `NewStream`, the four `bootstrap` axioms (7) | every target is a fixed variable: `Canceled`, `DeadlineExceeded`, `io.EOF`, `io.ErrUnexpectedEOF`, `os.ErrNotExist` |
| the type tokens of the `reflect` and `reflectlite` models (`directlyAssignable`, `isDefined`, `tokIdent`, `Copy`) | `reflect.Append`, `reflect.Value.Set`, `reflect.Copy`; `Serve`, `Invoke`, `NewStream`; `bootstrap` (10) | a token is `any((*T)(nil))`, a pointer, whatever `T` is. `reflSliceV` and `reflZero` are opaque, so the `reflect` statements do not say it |
| `children`, a map keyed by `canceler`: `context.go:411,502` | `WithCancelValCtx.wp_core`, `v3rpc.wp_WithTimeout_weak`, Net's `http.Serve`, `Serve`, `Invoke`, `NewStream`, `bootstrap` (10) | `canceler` has an unexported method and `context` passes only pointers |
| `Backend.Defrag`: `os.CreateTemp`'s `os.IsExist`, and a `sync.Map` of bucket names | `bootstrap` (4) | `os.ErrExist` is a pointer; the map's keys are strings |

`bootstrap` is `wp_proof_dist`, `wp_proofOne`, `wp_proofRestart` and `wp_proofUnserved`.

### The rest

- **No interface comparison reached but with nil or a comparable side**: the `proto` axioms, `io.Pipe`, `CloseWithError`,
  `MultiReader`, the `ReadAll` and `URLString` axioms, `fmt.Errorf`'s three, `rand.Int63n`, `binary.WriteUint8`, `NewBackendQuota`,
  `WithKeepaliveParams`, `DescribeConfChange`, zerolog's, `bridge`'s, Net's `ServeHTTP` and `ReadResponse`, `reflect.New`,
  `MakeSlice` and `Zero`.
- **Generic code** reached (`strconv.bsearch`, `slices.Index`, `cmp.isNaN`, `net/http`'s `mapping`) is instantiated at integers,
  strings or other ordered types, never an interface.
- **No `switch` compares two unknown interfaces**: those reached on an interface value have fixed variables as cases.

### Is the list complete

332 axioms: the baseline's 336 less the 4 gone with this pin. Each axiom's function was looked up in the translations of its own tree.
Rows missing from the audit's table: `http.ReqBodyClose_implOk`, `RespClose_implOk` and `RespCloseAny_implOk` cover the translated
`noBody.Close`, which only returns nil. The audit's list calls the four `bootstrap` axioms' body opaque: `bootstrap` is translated here,
and 27 functions it reaches are opaque. The main tree's `net/http` functions are opaque; only `Net/`'s three axioms are about bodies.

### Not decided

- **Opaque code.** Nothing can be said of a comparison inside it: the 27 functions under `bootstrap`, 13 under Net's `http.Serve`, a few
  under the others, and go-redis's variable initializers (its translated initializer has no comparison of its own).
- **Calls through an interface.** The script does not follow them. Instead, every translated function that compares two unknown
  interfaces was listed and checked by hand against the interface calls reached; `Backend.Defrag` came from that. A user's
  interceptor, handler or resolver is answered for by its own contract in the statement.
- **`httpPredsLit`'s opaque predicates** (`netErrRaw` and the others) do not say which error types occur, so for the `Is` methods of
  net/http's errors only the translated ones were read; each compares with a fixed variable.
