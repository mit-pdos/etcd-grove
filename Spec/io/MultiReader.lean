/-
`io.MultiReader(buf, rc)` (names only in Perennial; rafthttp stage 7b, D42, 2026-10-24, statement
for review): the snapshot sender's body (`createSnapBody`), the envelope's buffer followed by the
merged message's reader. The trust boundary (an axiom once the sender's proof uses it, stage 7d),
stated over the buffer's bytes (`bufferM.ownBuffer`, `Proof/bytes/Buffer.lean`), the reader's
complete streams (`backend.readerStreams`, D22's: `Proof/go_etcd_io/etcd/server/v3/storage/backend/
InvSnapshot.lean`) and the HTTP boundary's stream contract (`http.streamReads`: its reads; ttlhttp F2,
2026-12-05: until then `http.streamHas`, which now also states a `Close`, which a `*multiReader` lacks,
`Proof/net/http/Boundary.lean`). Go's `MultiReader` reads its readers in turn, each to its `EOF`,
and returns `EOF` only after the last one's: every prefix it yields is comparable with the
buffer's bytes `pre`, and a complete stream is `pre` followed by a complete stream of `rc`.
(F2b-2's chain, 2026-12-05) Its `Read` errors other than `io.EOF` are `http.errStrOk`: a
`*bytes.Buffer`'s `Read` fails only with `io.EOF`, which `MultiReader` swallows, and `rc`'s errors
other than `io.EOF` are passed on unchanged, which `readerStreams` says are `errStrOk`
(`notes/axiom-review/stream-read-errstr.md`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.net.http.Boundary
public import Proof.bytes.Buffer
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `io.MultiReader(buf, rc)` of a buffer holding `pre` (as an `io.Reader`) and a reader of
complete streams in `Φ` (both taken): a reader of the stream `pre ++ t`, `t` a complete stream of
`rc`'s (see the file header). (#94 `dyn`, 2026-12-15) The reader is a `*multiReader` (go1.27.3
`src/io/multi.go:73-77`, `return &multiReader{r}`): the post pins its type, so that its `Read` is
Perennial's translated `multiReader.Read` (pinned by `io.Assumptions`, which the axiom takes); until then
the reader's dynamic type was unconstrained and its `Read` any table entry. (#94 pinE, 2026-12-16) The
error predicate `E` is the caller's: the reader's errors other than `io.EOF` are `rc`'s, passed on unchanged
(go1.27.3 `src/io/multi.go:26-38`: a `*bytes.Buffer`'s `Read` fails only with `io.EOF`,
`bytes/buffer.go`, which `multiReader.Read` swallows before the last reader, `multi.go:27-36`; any other
error of a reader is returned as is, `multi.go:32-37`), so the post states of them the `E` that `readerStreams rc Φ E` states of
`rc`'s, and claims nothing of errors of a type it does not know; until then it claimed `http.errStrOk`
itself, of whatever `rc` returns.

(2026-12-23, #91) `io` is initialized: the `*multiReader`'s `Read` loads `io.EOF`. Not asked: that `rc` is not itself a
`*multiReader`, which `Read` flattens (`multi.go:20-25`); the only caller does not know its reader's type
(`notes/axiom-review/translated-bodies.md`, F7). -/
abbrev io.MultiReader.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (b : Loc) (pre : List w8) (rc : GoInterface)
    (Φ : List w8 → Prop) (E : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      sl ↦*{dq} [interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #b, rc] ∗
      bufferM.ownBuffer (GF := GF) b pre ∗ backend.readerStreams rc Φ E }}
    (App (Val (@! _root_.Perennial.io.MultiReader)) (Val #sl))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.multiReader.ty) #l);
      http.streamReads (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.multiReader.ty) #l)
        (fun x => x <+: pre ∨ pre <+: x) (fun x => ∃ t, x = pre ++ t ∧ Φ t) E }}

end spec

end EtcdGrove
end Perennial
