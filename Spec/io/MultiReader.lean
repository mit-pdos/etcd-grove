/-
`io.MultiReader(buf, rd)` (names only in this repository's model; rafthttp stage 7b, D42, 2026-10-24,
statement for review): the snapshot sender's body (`createSnapBody`), the envelope's buffer followed by
the payload's reader. The trust boundary (an axiom once the sender's proof uses it, stage 7d),
stated over the buffer's bytes (`bufferM.ownBuffer`, `Proof/bytes/Buffer.lean`) and the HTTP
boundary's stream contracts (`http.streamReaderOk`, `http.streamHasF`, `Proof/net/http/`). Go's
`MultiReader` reads its readers in turn, each to its `EOF`, and returns `EOF` only after the last
one's: every prefix it yields is comparable with the buffer's bytes `pre`, and a complete stream is
`pre` followed by a complete stream of `rd`. (pr-nocrash/etcd-22953, 2026-11-28) Stated over any
reader of the stream contract (`streamReaderOk`, until then the merged message's reader of complete
streams, `backend.readerStreams`), with a resource `F` its `Read`s are handed and give back, which
the multi-reader's `Read`s are handed and give back too (`streamHasF`; the snapshot digest's
trailer map): `MultiReader`'s `Read` calls the current reader's `Read` once, in its own call.
(Perennial's `io.MultiReader` is translated and proved since, over `io.readerOk`, but its state
drops a reader's state at its `EOF`, so a resource kept through every `Read` is not expressible;
`notes/perennial-changes.md`.) Lean-first (no Rocq counterpart).
-/
module

public import Proof.net.http.Boundary
public import Proof.bytes.Buffer
public import Proof.net.http.Trailer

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

/-- `io.MultiReader(buf, rd)` of a buffer holding `pre` (as an `io.Reader`) and a reader of the
stream in `Φ` from the state `Src`, its `Read`s handed `F` (all taken): a reader of the stream
`pre ++ t`, `t` a complete stream of `rd`'s, its `Read`s handed `F` (see the file header). -/
abbrev io.MultiReader.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (b : Loc) (pre : List w8) (rd : GoInterface)
    (Src : List w8 → IProp GF) (F : IProp GF) (Φ : List w8 → Prop) (e : GoInterface),
  {{ sl ↦*{dq} [interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #b, rd] ∗
      bufferM.ownBuffer (GF := GF) b pre ∗
      http.streamReaderOk rd (fun r => iprop(Src r ∗ F)) (fun _ => True) Φ e ∗ http.ioEOF e ∗
      Src [] ∗ F }}
    (App (Val (@! _root_.Perennial.io.MultiReader)) (Val #sl))
  {{ (mr : GoInterface), RET #mr;
      http.streamHasF mr F (fun x => x <+: pre ∨ pre <+: x) (fun x => ∃ t, x = pre ++ t ∧ Φ t) }}

end spec

end EtcdGrove
end Perennial
