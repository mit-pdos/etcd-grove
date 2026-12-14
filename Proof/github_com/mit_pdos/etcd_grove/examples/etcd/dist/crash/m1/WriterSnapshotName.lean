/- I-L, I-S. The selected writer family is indexed by the original writer
name. The apply thread carries that name through every backend swap. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

open Classical in
/-- Ordinary jobs preserve the writer name with the carry resource. Only
the backend-specific observer may change when a snapshot is installed. -/
def SnapshotRow.atWriter (row : SnapshotRow (GF := GF)) (w : GName) :
    SnapshotRow (GF := GF) where
  own := row.own
  carry := fun lw => if lw = w then row.carry lw else iprop(False)
  be := fun s E lw => if lw = w then row.be s E lw else iprop(False)
  excl := row.excl
  image := row.image
  view := by
    intro s E lw
    by_cases h : lw = w
    · simp only [ite_eq_left h]; exact row.view s E lw
    simp only [ite_eq_right h]
    constructor
    · iintro H; iexfalso; iexact H
    iintro ⟨-,H,-⟩; iexact H

/-- At startup and after Restore, the original proof of backend ownership
is enough to re-establish the selected row. -/
theorem SnapshotRow.atWriter_be (row : SnapshotRow (GF := GF)) (w : GName)
    (s : Loc) (E : apply.AEnv GF) :
    (row.atWriter w).be s E w = row.be s E w := by
  simp only [SnapshotRow.atWriter, ite_true]

/-- The job need not assume that its request names were supplied by a
particular startup. The apply thread itself identifies the writer. -/
theorem srvApplyKVM_atWriter (row : SnapshotRow (GF := GF)) (w : GName)
    (s : Loc) (E : apply.AEnv GF) (γw : GName) (γ : ApplyNames) (lw : GName)
    (x : apply.ApplyKV) (st : auth.AuthState) (Ch : apply.KChan GF) :
    srvApplyKVM s E γw γ lw x st ((row.atWriter w).be s E lw) Ch ⊣⊢
      ⌜lw = w⌝ ∗ srvApplyKVM s E γw γ lw x st (row.be s E lw) Ch := by
  by_cases h : lw = w
  · subst lw
    rw [SnapshotRow.atWriter_be]
    constructor
    · iintro H; iframe H; ipureintro; rfl
    iintro ⟨-,H⟩; iexact H
  simp only [SnapshotRow.atWriter, ite_eq_right h, srvApplyKVM, srvApplyKVOn]
  constructor
  · iintro ⟨%ua,-,-,-,-,H,-⟩; iexfalso; iexact H
  iintro ⟨%heq,-⟩; exact absurd heq h

end Perennial.EtcdGrove
