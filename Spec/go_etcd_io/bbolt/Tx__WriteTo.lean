/-
`Tx.WriteTo` (bbolt), for a read transaction (session S4, D-I6 of
`notes/bbolt-integration-plan.md`): the transaction's whole database written to an `io.Writer`
(two meta pages, then the file's pages below the high-water mark, read through the database's
`*os.File`). The writer's contract is `io.writerOkLe w (bs₀.length + boltMaxMapSize) Wr B` (`Proof/io/SectionReader.lean`: `Write`
promised only while the bytes written past the writer's first `bs₀` fit in `boltMaxMapSize`, as every prefix of the image does; #88 W3e,
coordinator-E 7457573510, so that a `*os.File`'s bounded stream is one; an unbounded `io.writerOk` is one by
`io.writerOk_le`), with no
`ReadFrom` method (`io.writerPlain`: `io.CopyN` would hand it the reader). On success the bytes
written are an image of the transaction's data (`boltImage`) whose txid is at most the bound `T`
the caller named before the write (`boltTxLe tx γ T`, from `boltTx_le` with `⧖ T`: #88, the fix of
`SaveDBFrom`'s receipt, so that a stream's contract, fixed before the write, can carry it); with
`⧖ T` that is their txid's receipt (`boltImageRcpt_of_le`, what `fileHolds_of_image` takes).
(#88, 2026-12-06, coordinator-E #88 7454063464 (a)) They are at most `boltMaxMapSize` long (the
high-water mark's pages, inside `maxMapSize` by the reader's committed state, `rdxC`), so that the dump
reopens with `Open` (`fileHoldsM_of_image`'s `hlen`).
On an error (#88 W3e, coordinator-E 7458132819) the writer is at some `Wr true (bs₀ ++ bs)`, or a `Write`
failed and left it broken (`B out xs`, the writer's own predicate: a file's writer gives its file back
through it).
Proof: `Proof/go_etcd_io/bbolt/Tx__WriteTo.lean`.
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import Proof.io.SectionReader
public import Proof.errors.ErrStr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- See the file header. -/
abbrev Tx.WriteTo.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName) (q : Qp) (D : Data)
    (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF) (B : List w8 → List w8 → IProp GF) (c : Bool)
    (bs₀ : List w8) (T : Nat),
  io.writerPlain w →
  {{ boltTx (GF := GF) tx γ q (TxView.ro D) ∗ boltTxLe tx γ T ∗ io.writerOkLe w (bs₀.length + boltMaxMapSize) Wr B http.errStrOk ∗
      Wr c bs₀ }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"WriteTo")) (Val #(GoInterface.ok w)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      boltTx tx γ q (TxView.ro D) ∗
        ((∃ bs : List w8, Wr true (bs₀ ++ bs) ∗
            ⌜err = GoInterface.nil ∧ boltImage bs D ∧ boltImageLe bs T ∧ bs.length ≤ boltMaxMapSize⌝) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗
            ((∃ bs : List w8, Wr true (bs₀ ++ bs)) ∨ (∃ out xs : List w8, B out xs)))) }}

end spec

end bbolt
end EtcdGrove
end Perennial
