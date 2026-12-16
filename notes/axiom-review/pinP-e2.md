# #94 pinP (helper e2): `bytes.NewReader`, `io.Pipe`, four `reflect` entries, craq's `log` (2026-12-16, zeldovich-proving-2)

The standard-library batch of #94's remaining pin rows (design #94 7757947606, approved by coordinator-E
7757960341). Perennial's branch `pinP-stdlib-pins` (`faf012e57`) translates `bytes.NewReader` and io's
`pipe.go`, and pins `reflect.{Copy, DeepEqual, Value.Addr, rtype.String}` and `log.{Default,
(*Logger).Printf, (*Logger).Println}` to `opaque X.impl [GooseExts] [GoGlobalContext] : val`
(`Perennial/TrustedCode/{reflect,log}.lean`; Perennial claims nothing about them). The recipe for the
opaques is N's (`pinN8-small.md`): the axiom restated as `X.implOk : X.implSpec X.impl` with the old
binders, the old `X.wp_proof` a theorem from it, and a witness `X.implOk_witness` where one produces the
real post. Go sources: go1.26.11 (Perennial's standard library).

Nothing found false.

| axiom (new) | was | Go (go1.26.11) | outcome |
|---|---|---|---|
| — (theorem `bytes.NewReader.wp_proof`) | axiom `bytes.NewReader.wp_proof` | `bytes/reader.go:159` `return &Reader{b, 0, -1}` | **proved** over the translated body (-1 axiom) |
| `io.Pipe.wp_proof` | same, without the class | `io/pipe.go:195` | stays an axiom, now about the translated body; takes `[io.Assumptions]` (binder-only) |
| `io.PipeWriter.CloseWithError.wp_proof` | same, without the class | `io/pipe.go:176`, `98-105` | stays an axiom (not proved: below); takes `[io.Assumptions]` (binder-only) |
| `reflect.rtype.String.implOk` | `reflect.rtype.String.wp_proof` | `reflect/type.go:601` | implOk + witness `λ t _, ""` |
| `reflect.Value.Addr.implOk` | `reflect.Value.Addr.wp_proof` | `reflect/value.go:269-277` | implOk + witness `ValueOf(v.ptr)`; the axiom takes `[HasExt reflectExt]` too |
| `reflect.Copy.implOk` | `reflect.Copy.wp_proof` | `reflect/value.go:2820` | implOk, option (a) |
| `reflect.DeepEqual.implOk_pgidSet` | `reflect.DeepEqual.wp_proof_pgidSet` | `reflect/deepequal.go:229` | implOk, option (a) |
| `reflect.DeepEqual.implOk_k8s` | `reflect.DeepEqual.wp_proof_k8s` | `reflect/deepequal.go:229` | implOk, option (a) |
| `go_craq.LogDefault.implOk` | `go_craq.LogDefault.wp_proof` | `log/log.go:87,90` `return std` | implOk + witness (a fresh `Logger`; `StdLogger := True`) |
| `go_craq.LoggerPrintf.implOk` | `go_craq.LoggerPrintf.wp_proof` | `log/log.go:266` | implOk + witness `λ l f v, ()` |
| `go_craq.LoggerPrintln.implOk` | `go_craq.LoggerPrintln.wp_proof` | `log/log.go:274` | implOk + witness `λ l v, ()` |

## `bytes.NewReader`: proved

`Proof/bytes/NewReader.lean`: `wp_auto` over the body (allocation of the `Reader{b, 0, -1}`), then
`bytes.readerAt l bs` with `all = bs`, the caller's share `dq`, `i = 0`. The spec
(`Spec/bytes/NewReader.lean`) takes `[bytes.Assumptions]` (it pins `NewReader_unfold`; binder-only, E
7746784931); its one user, `leasehttp.TimeToLiveHTTP`, and the etcdserver `Link` find it from their
package's `Assumptions`.

## `io.Pipe`, `CloseWithError`

Binder-only: both axioms take `[_root_.Perennial.io.Assumptions]`, which pins `Pipe_unfold` and, through
`PipeWriter.TypeAssumptions`/`PipeReader.TypeAssumptions`, the methods `(*PipeWriter).{Write, Close,
CloseWithError}` and `(*PipeReader).{Read, Close, CloseWithError}`. So the rows `unpinned io.Pipe`,
`unpinned *io.PipeWriter.CloseWithError` and the dyn rows `.Write`/`.Close` (methods of `ptr PipeWriter`,
the type the post fixes, and of `ptr PipeReader`, the type `rcCloseOk`'s interface fixes) should clear.

**`CloseWithError` not proved.** Its body is `w.r.pipe.closeWrite(err)` (`pipe.go:176`): `werr.Store(err
or EOF)` (a mutex-guarded `onceError`), `once.Do(close(done))`, return nil. The precondition is `io.pipeW
pw Φ T c bs` (`Proof/io/Defs.lean`), an `opaque` predicate with no definition and no law: nothing says
`pw` is a `*PipeWriter` over a `pipe` whose `werr`/`once`/`done` the proof may use, nor how to produce
`T` (`if c then T`). Proving it means defining `pipeW` (and the reader's `backend.readerStreams`) as the
pipe's ghost state, and then `io.Pipe.wp_proof` must establish it and its `writerOk` (the real `Write`:
the `wrMu` lock, the unbuffered `wrCh`/`rdCh` handshake, `select` on `done`) and the reader's contracts:
the whole pipe proof, which the axiom's docstring already names as what would discharge both. Follow-up,
not this batch.

**The dyn rows `.Error`/`.Is`/`.Unwrap`** come from `http.errStrOk` (`Proof/errors/ErrStr.lean:54`), the
error predicate of the writer's contract: its `methods ei.ty "Error"` and `errTreeOk ei` are over an
existential type. A type fact can fix them. Every error path of the translated `Write` (go1.26.11
`pipe.go:76-96`) returns `p.writeCloseError()` (`117-123`): `rerr` when the writer has not closed and
the reader has, else `ErrClosedPipe`. `rerr` is what the reader's `closeRead` stored (`67-74`), with nil
stored as `ErrClosedPipe`. The model gives the reader end only `Read` (`readerStreams`) and `Close`
(`rcCloseOk`: `CloseWithError(nil)`, `139-141`), never the reader's `CloseWithError(e)`
(`pipe-write-errstr.md`). So under the model every `Write` error is `ErrClosedPipe` (`36`:
`errors.New`, an `*errors.errorString`). A post giving the writer's contract at the error predicate
`fun e => e = nil ∨ e = ErrClosedPipe's value` (an `interface.mkOk (ptr errors.errorString) #x`) would
make `.Error` the pinned `(*errorString).Error` and decide `.Is`/`.Unwrap` (not in `*errorString`'s
method set, G-2). This is a spec change (the post claims more; callers use `errStrOk`, so a lemma from
the narrow predicate to `errStrOk` (`errorString_errStrOk`) is needed where the contract is used). Not
made here: proposed for the lead/E.

## `reflect`

The spec files are unchanged. Each axiom takes `[_root_.Perennial.reflect.Assumptions]` (it pins
`Copy_unfold`, `DeepEqual_unfold`, `Value.TypeAssumptions.Addr_unfold`/`ptr_Addr_unfold`,
`rtype.TypeAssumptions.String_unfold`). The old `wp_proof` names are theorems (`func_unfold`, or the
method's wrapper over `implOk`), so the Links still name them.

- **`rtype.String`**: the post is "some string". Witness `λ t _, #""`.
- **`Value.Addr`**: the post is `reflPtr w T p` for a `reflElem v T p` receiver. Go: on an addressable
  value, `Value{ptrTo(v.typ()), v.ptr, fl | Pointer}` with `fl` the `flagRO` bits (`value.go:269-277`). A
  `reflElem` has none, so the flag is `Pointer` (22) and the pointer is `v.ptr`. That is the model's
  `reflPtr` (`Perennial/Proof/reflect/Values.lean:46`). Witness `λ v _, ValueOf(v.ptr)`: a `reflElem`'s
  `ptr` is `any(p)` for `p : *T`, and `reflect.wp_ValueOf_reflPtr` (Perennial
  `Proof/reflect/Results.lean:75`, over the model's translated `ValueOf`) gives the `reflPtr`. That lemma
  takes `[HasExt reflectExt]`, so the axiom takes it too (a witness takes no class its axiom lacks, E
  7752184518). Its one user, `store.stateFromEtcdResponse`, already does. `etc/gen-link.py --k8s-etcd3`
  regenerated `reflect.Value.wp_Addr` with the binder.
- **`Copy`, option (a)**: "witness needs a shared model of `reflSliceV`". The precondition's
  `reflSliceV w Obj.ty sd` is an `opaque` predicate of this repository (`Proof/reflect/Values.lean:97`),
  shared with the `MakeSlice`/`Append` axioms. The post copies `min` typed elements from `v`'s slice
  into `sd` (`typedslicecopy`). A witness has to decode `w` to `sd`, which only a shared model of a
  slice's `reflect.Value` (with `MakeSlice`/`Append`) gives.
- **`DeepEqual`, both, option (a)**: "witness needs a shared model of `deepValueEqual`". `_pgidSet`
  decides key-set equality of two `map[Pgid]struct{}`. `_k8s` decides equality of the deep values
  `k8sDeep.deepRep` represents (pointers, structs, interfaces, slices and maps, recursively). Both are
  over one opaque, so one model of `deepValueEqual` (iteration over maps, recursion over `deepRep`'s
  memory) would witness both.

## craq's `log` (`Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean`)

The three `implSpec`s take the body and a predicate `std` in place of the opaque `StdLogger`, as
prometheus's `implSpec`s take `vecLabels`/`histogramOk` (N1). So a witness may interpret both opaques,
and the axioms are stated at `StdLogger`. Each axiom takes `go.Semantics`, `log.Assumptions` (pinning
`Default_unfold`, `ptr_Printf_unfold`, `ptr_Println_unfold`), `store.Assumptions` and
`transport.Assumptions` (the old section classes, now `include`d explicitly).

- **`LogDefault`**: the witness is `λ _, let l := new(Logger) in l`, with `std := fun _ => True`. It
  gives the real post: `l ≠ null` (`typedPointsto_not_null`) and `std l`. In Go, `std` is set once by
  the initializer (`log.go:87`) and is not nil.
- **`LoggerPrintf`/`LoggerPrintln`**: the witnesses return `()` with the slice and the operands' `argOk`
  untouched, `std := fun _ => True`. They give the real post (the precondition back). Their dyn rows
  `.Error` come from `argOk`'s `errPlain` disjunct (an error's `Error()` WP over an existential type,
  `Net/Proof/models_lab/ErrFmt.lean`). A valid witness clears an axiom's `dyn` findings
  (`etc/pin-check.py`), and these witnesses never call `Error`, so they should clear both rows. The type
  is not pinned, but no table choice refutes the axiom.

`#print axioms` of every witness (and of `bytes.NewReader.wp_proof`): Lean's three only (`propext`,
`Classical.choice`, `Quot.sound`), checked on the VM.
