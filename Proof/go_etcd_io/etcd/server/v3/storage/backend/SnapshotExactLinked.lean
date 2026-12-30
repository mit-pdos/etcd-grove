/-
Prepare the two measured snapshot shares for Maintenance.Snapshot before starting
the writer. The bbolt reserve law is proved in the linked Tx.Size proof.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions]

/-- Name the writer's transaction bound and image size before forking. Both halves
carry the same measurement, even if the writer starts before Size. -/
theorem snapOpenQ_measure (sp : Loc) (D : Data) (γ : GName) (q : Qp)
    (F : IProp GF := threadTokFrom 1) :
    snapOpenQ (GF := GF) sp D γ q F ⊢ ∃ T size : Nat, ⧖ T ∗
      ⌜0 < size ∧ size ≤ bbolt.boltMaxMapSize⌝ ∗
      measuredShare sp D γ q.half T size F ∗ measuredShare sp D γ q.half T size F := by
  iintro H
  icases snapOpenQ_le sp D γ q F $$ H with ⟨%T, #HT, Hs⟩
  iunfold snapOpenLe at Hs
  icases Hs with ⟨%tx, %γd, #Ha, Hg, Hl, #Hle⟩
  icases (ghostVar_split_half (GF := GF) γ q (tx, γd)).1 $$ Hg with ⟨Hg1, Hg2⟩
  icases (txLive_split_half tx γd q _).1 $$ Hl with ⟨H1, H2⟩
  icases (txLive_split_half tx γd q.half _).1 $$ H1 with ⟨Hl1, Hr1⟩
  icases (txLive_split_half tx γd q.half _).1 $$ H2 with ⟨Hl2, Hr2⟩
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [txLive, onFs_none hfs]
    iexfalso; iexact Hl1
  · simp only [measuredShare, txLive, onFs_some hfs]
    icases bbolt.Tx.Size.specExact.reserve tx γd q.half.half D $$ Hr1 with ⟨%s, %hs, Hm1⟩
    icases bbolt.Tx.Size.specExact.reserve tx γd q.half.half D $$ Hr2 with ⟨%t, -, Hm2⟩
    icases bbolt.Tx.Size.specExact.measured.agree_keep tx s t _ _ $$ [$Hm1 $Hm2] with
      ⟨Hm1, Hm2, %he⟩
    subst t
    iexists T, s
    iframe HT %hs
    isplitl [Hg1 Hl1 Hm1]
    · iexists tx, γd; iframe Ha Hg1 Hl1 Hm1 Hle
    · iexists tx, γd; iframe Ha Hg2 Hl2 Hm2 Hle

theorem snapOpenQ_measure_law_holds : snapOpenQ_measure.law (GF := GF) :=
  fun sp D γ q => snapOpenQ_measure sp D γ q

end Perennial.EtcdGrove.backend
