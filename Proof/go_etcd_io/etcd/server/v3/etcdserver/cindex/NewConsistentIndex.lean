/-
Proof of `Spec/NewConsistentIndex.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

theorem NewConsistentIndex.wp_proof :
    NewConsistentIndex.spec (GF := GF) (hG := hG) := by
  intro be P
  wp_start
  wp_auto
  wp_alloc ci as Hci
  iStructNamed Hci
  imod ghostVar_alloc (GF := GF) (W64 0) with ⟨%γi, Hg⟩
  icases ghostVar_split γi (W64 0) (1 : Qp).half (1 : Qp).half $$ [Hg] with ⟨Hg1, Hg2⟩
  · rw [Qp.half_add_half]; iexact Hg
  imod ghostVar_alloc (GF := GF) (W64 0) with ⟨%γk, Hk⟩
  icases ghostVar_split γk (W64 0) (1 : Qp).half (1 : Qp).half $$ [Hk] with ⟨Hk1, Hk2⟩
  · rw [Qp.half_add_half]; iexact Hk
  imod ghostVar_alloc (GF := GF) (W64 0) with ⟨%γr, Hr⟩
  icases ghostVar_split γr (W64 0) (1 : Qp).half (1 : Qp).half $$ [Hr] with ⟨Hr1, Hr2⟩
  · rw [Qp.half_add_half]; iexact Hr
  -- (I-CU; W68) the raft term's history cell, pending
  imod dghostVar_alloc (GF := GF) false with ⟨%γs, Hs⟩
  imod inv_alloc ciN ⊤ (ciInv (hG := hG) ci ⟨γi, γk, γr, γs⟩) $$ [consistentIndex Hg2 Hk1] with #Hinv
  · inext
    iunfold ciInv
    iexists (W64 0)
    iframe
  imod sync.init_Mutex (ciPairInv (hG := hG) ci ⟨γi, γk, γr, γs⟩ P) ⊤ (ciPairMuAddr ci) $$ pairMu
    [term raftTerm Hk2 Hr2] with #Hpmu
  · inext; iunfold ciPairInv; iexists (W64 0), (W64 0), (W64 0); iframe
    isplitr
    · ileft; ipureintro; rfl
    · iunfold rsP; ileft; ipureintro; rfl
  ihave ⟨Hbe1, Hbe2⟩ := (ciBe_halves ci be).2 $$ be
  imod sync.init_Mutex (ciLockInv (hG := hG) ci) ⊤ (ciMutexAddr ci) $$ mutex [Hbe1] with #Hmu
  · inext; iunfold ciLockInv; iexists be; iexact Hbe1
  wp_auto
  iapply HΦ $$ %ci %(⟨γi, γk, γr, γs⟩ : CINames)
  iunfold isCI
  iunfold ciIdx
  iunfold ciApplying
  iunfold ciOwner
  iunfold ciRaftTerm
  iframe Hinv Hmu Hpmu Hg1 Hbe2 Hr1
  iframe
  iunfold rsA; ileft; iunfold rsPend; iframe Hs; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
