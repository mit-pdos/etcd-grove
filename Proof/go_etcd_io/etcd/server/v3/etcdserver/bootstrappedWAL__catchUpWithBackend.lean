/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedWAL__catchUpWithBackend.lean` (bootstrap restart
S2, 2026-12-02): `schema.ReadConsistentIndex(be.ReadTx())` at the backend's view, whose index is at most the WAL's
commit, so the first `return nil`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedWAL__catchUpWithBackend
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndexRaftTerm
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.fmt.Errorf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- A hard state that may be `nil` is persistent (`hsRO`'s parts are). -/
private instance hsOpt_persistent' (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- `p.GetCommit()` of a hard state that may be `nil` (`hsOpt`): its commit. -/
private theorem getCommit_hsOpt (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGC.2 $$ Hpkg HΦ
  · iapply (hGC.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

set_option hygiene false in
/-- A refusal of `catchUpWithBackend` (`bootstrap.go:786-793`): `fmt.Errorf(…, cfg.BackendPath(), ci,
wal.st.GetCommit())`, returned with nothing written (post branch 2). -/
local macro "cu_refuse" : tactic => `(tactic| (
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [] as -
  · iframe DataDirF
    iPkgInit
  (try wp_auto)
  wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
  · iexact Hst
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply hEf _ _ _ _ $$ [Hasl] as %ef -
  · simp only [show sint.nat (W64 (0 + 1)) = 1 by rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 by rfl,
      List.set_cons_succ, List.set_cons_zero]
    iframe Hasl
    isplitr
    · iPkgInit
    fmt_args_ok
  (try wp_auto)
  ihave Hw : (w ↦ bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply HΦ
  iframe HRT
  iright; ileft
  isplitr
  · ipureintro; simp
  iframe Hw Hst Hkr
  iexists m
  iframe Hm
  ipureintro; exact hlt))

theorem bootstrappedWAL.catchUpWithBackend.wp_proof
    (hR : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hRT : schema.ReadConsistentIndexRaftTerm.spec (GF := GF) (hG := hG))
    (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hEf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG) := by
  intro cfg w bw hs be E View RT BL ViewR CIf a inj γ sdq so esL ents Kr Qsv Qsn Qcl KB
  wp_start as ⟨Hw, #Hst, #Hbe, HRT, #Hci, #Hdd, Hkr, Hkit⟩
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  ihave #Hbe' := Hbe
  iunfold isMetaBackend at Hbe'
  icases Hbe' with ⟨%bi, %Hbi, #HReadTx⟩
  subst Hbi
  dsimp only
  wp_apply HReadTx as %rt ⟨#Hrt, -⟩
  (try wp_auto)
  wp_apply_core (hR rt E View RT) $$ [HRT] [HΦ Hw Hkr Hkit wal cfg be lg «$res0»]
  · iframe Hsch HRT
    iapply metaReadTx_monoR rt E View RT ViewR (fun _ => iprop(True)) $$ [] Hrt
    iintro !> %_ _
    itrivial
  iapply readCIAU_wand $$ Hci
  iintro %m #Hm HRT
  (try wp_auto)
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
  iStructNamedPrefix Hw "W"
  (try wp_auto)
  wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
  · iexact Hst
  (try wp_auto)
  by_cases hle : uint.Z m.1 ≤ uint.Z hs.Commit'
  · -- branch 1: the backend is not ahead
    rw [decide_eq_true hle]
    (try wp_auto)
    ihave Hw : (w ↦ bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iapply typedPointsto_combine _ _ _ Hwnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe HRT
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hw Hst Hkr
    iexists m
    iframe Hm
    ipureintro; word
  · rw [decide_eq_false hle]
    (try wp_auto)
    -- the backend is ahead: `cfg.DataDir`'s bound, the caller's (ledger 2026-12-10, E #84 7594156391)
    have hlt : uint.nat hs.Commit' < uint.nat m.1 := by word
    ihave %hdd := Hdd $$ %m Hm %hlt
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    by_cases hct : m.2 = W64 0
    · -- refusal 1: no term saved with the index
      rw [decide_eq_true hct]
      (try wp_auto)
      cu_refuse
    rw [decide_eq_false hct]
    (try wp_auto)
    -- `schema.ReadConsistentIndexRaftTerm(be.ReadTx())`
    wp_apply HReadTx as %rt2 ⟨#Hrt2, -⟩
    (try wp_auto)
    wp_apply_core (hRT rt2 E View RT ViewR) $$ [HRT]
      [HΦ Hkr Hkit «$res0» wal be lg ci ciTerm Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iframe Hsch HRT Hrt2
    iintro %x HvR HRT
    (try wp_auto)
    rcases x with _ | ⟨ri, rtm⟩ <;> simp only [raftTermRet]
    · -- refusal 2: no raft term saved
      (try wp_auto)
      cu_refuse
    by_cases hri : ri = m.1
    rotate_left
    · -- refusal 2: the raft term saved at another index
      (try wp_auto)
      (try rw [decide_eq_false hri])
      (try wp_auto)
      cu_refuse
    subst hri
    sorry -- WIP (M5 bootfix step 3): the write path, cases A and B (share form, Round 9)

end proof

end EtcdGrove
end Perennial
