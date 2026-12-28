/-
The maintenance RPC forks the snapshot writer before calling Size. Reserve the same
measurement for both goroutines before creating the pipe (`SnapshotExactLinked`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Spec.go_etcd_io.bbolt.Tx__Size

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.backend

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- A share of a snapshot with a fixed image size and transaction ID bound.
Half of its read transaction is available to the method. The other half witnesses
the size, and is returned when the measurements are compared. -/
def measuredShare (sp : Loc) (D : Data) (γ : GName) (q : Qp) (T size : Nat)
    (F : IProp GF := threadTokFrom 1) : IProp GF :=
  iprop(∃ (tx : Loc) (γd : DBNames), snapAt sp γ tx γd F ∗ ghostVar γ q (tx, γd) ∗
    txLive tx γd q.half (bbolt.TxView.ro D) ∗
    bbolt.Tx.Size.specExact.measured tx size (txLive tx γd q.half (bbolt.TxView.ro D)) ∗
    onFs (bbolt.boltTxLe tx γd T))

/-- Name the snapshot's transaction bound and image size, both halves of the share carrying them:
`snapOpenQ_measure` (`SnapshotExactLinked.lean`), stated here for the proofs that take it. -/
abbrev snapOpenQ_measure.law : Prop :=
  ∀ (sp : Loc) (D : Data) (γ : GName) (q : Qp),
    snapOpenQ (GF := GF) sp D γ q ⊢ ∃ T size : Nat, ⧖ T ∗
      ⌜0 < size ∧ size ≤ bbolt.boltMaxMapSize⌝ ∗
      measuredShare sp D γ q.half T size ∗ measuredShare sp D γ q.half T size

end Perennial.EtcdGrove.backend
