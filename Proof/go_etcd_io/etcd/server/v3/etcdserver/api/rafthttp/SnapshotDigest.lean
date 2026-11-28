/-
**rafthttp's snapshot digest reader** (`snapshot_digest.go`, etcd-io/etcd#22953; pr-nocrash/etcd-22953,
2026-11-28): the vocabulary of the specs of `newSnapshotDigestReader`, `snapshotDigestReader.Read` and
`snapshotPayloadReader`. Lean-first.

A `*snapshotDigestReader` `d` wraps a reader of a stream (`http.strongReaderOk`, from the state `Src`)
and a SHA-256 hash; each `Read` reads the wrapped reader, hashes what it read, and at its `EOF` calls
`finish` with the digest's hex string, whose error (if any) it returns in place of `EOF`; the first
error is then returned by every later `Read`. So it reads the same stream: what it has read is in
`Pre`, and `EOF` comes only at a complete stream (`Φ`). `finish` is called with the wrapped reader's
state and a resource `F` the `Read`s are handed (`digestFinOk`): the receiver's checks the request's
trailer (lent by the body's state, `http.bodyStream_trailer`), the sender's sets it (`F`, the trailer
map, which the transport hands every `Read` of the request's body: `http.streamHasTr`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Snapshot
public import Proof.net.http.Trailer
public import Spec.crypto.sha256.New

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

/-- A closure value is the function of its parts. -/
theorem recV_func [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
    [go.Semantics] (f x : Binder) (e : Expr) : (RecV f x e : val) = #(func.mk f x e) := by
  rw [go.intoVal_unfold GoFunc]


section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A digest reader's `finish`** (persistent): called with a string, from the wrapped reader's
state `Src r` and `F`, it returns some error and gives both back. -/
def digestFinOk (f : GoFunc) (Src : List w8 → IProp GF) (F : IProp GF) : IProp GF :=
  iprop(□ ∀ (r : List w8) (s : GoString) (Ψ : val → IProp GF),
    Src r ∗ F -∗ ▷ (∀ err : GoInterface, Src r ∗ F -∗ Ψ #err) -∗
      WP (App (Val #f) (Val #s)) {{ Ψ }})

instance digestFinOk_persistent (f : GoFunc) (Src : List w8 → IProp GF) (F : IProp GF) :
    Persistent (digestFinOk f Src F) := by
  unfold digestFinOk; infer_instance

/-- **The digest reader at `d`, having read `r`** (exclusive): its fields (the wrapped reader, of
the stream from `Src`; a SHA-256 hash; `finish`; the error it stopped at, `end`), the wrapped
reader's state at `r`, what it has read in `Pre`, and, once it has stopped at `EOF` (`e`), a complete
stream. -/
def digestOwn (d : Loc) (Src : List w8 → IProp GF) (F : IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r : List w8) : IProp GF :=
  iprop(∃ (dv : rafthttp.snapshotDigestReader) (hi : GoInterfaceOk),
    d ↦ dv ∗ http.strongReaderOk dv.reader' Src Pre Φ e ∗ ⌜dv.hash' = GoInterface.ok hi⌝ ∗
    sha256.hashOwn hi ∗ sha256.hashOk hi ∗ digestFinOk dv.finish' Src F ∗ Src r ∗
    ⌜Pre r ∧ (dv.end' ≠ GoInterface.nil → dv.end' = e → Φ r)⌝)

end defs

end EtcdGrove
end Perennial
