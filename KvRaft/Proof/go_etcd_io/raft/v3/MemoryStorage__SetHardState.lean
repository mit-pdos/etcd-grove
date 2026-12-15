-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/MemoryStorage__SetHardState.lean` (etc/copy-part.py; rerun it, do not edit).
/- `MemoryStorage.SetHardState` (`storage.go:127`), proved 2026-10-12 (Lean-first); over the U8 v2 lock
invariant 2026-10-29. -/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.MemoryStorage__SetHardState

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem MemoryStorage.SetHardState.wp_proof :
    MemoryStorage.SetHardState.spec (GF := GF) (hG := hG) := by
  intro ms γs hs st hs'
  wp_start as ⟨Hmeta, #Hst⟩
  iunfold memStorMeta at Hmeta
  icases Hmeta with ⟨%n, %hp, Hmeta⟩
  iNamed Hmeta
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold memstorageInv at Hinv
  icases Hinv with ⟨%p, %ents, %M, %sv, Hinv⟩
  iNamedSuffix Hinv "_inv"
  iunfold memstorageFields at Hfields_inv
  icases Hfields_inv with ⟨%hp0, %es, %dummy, %nfi, %nli, %nen, %nte, %nsn, Hfields_inv⟩
  iNamedSuffix Hfields_inv "_f"
  icombine HhardState HhardState_f gives %Heq
  subst Heq
  ihave HhardState := (typedPointsto_half_split _ _ 1).2 $$ [HhardState HhardState_f]
  · iframe HhardState HhardState_f
  wp_auto
  icases (typedPointsto_half_split _ _ 1).1 $$ HhardState with ⟨HhardState, HhardState_f⟩
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HhardState_f
    Hents_f_f Hents_f Hents_cap_f Hcs_firstIndex_f Hcs_lastIndex_f Hcs_entries_f Hcs_term_f
    Hcs_snapshot_f Hlog_inv Hen_inv Hcp_inv Hsx_inv Hsl_inv Hsn_inv Hlk_inv]
  · unfold memstorageInv
    iexists p, ents, M, sv
    simp only [named]
    iframe # ∗
    isplitl
    · unfold memstorageFields
      iexists st, es, dummy, nfi, nli, nen, nte, nsn
      iframe
      ipureintro; exact Hdummy_f
    ipureintro; exact Hok_inv
  iapply HΦ
  unfold memStorMeta
  iexists n, st
  ihave #Hmu := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
  iframe # ∗

end proof

end EtcdGrove
end Perennial
