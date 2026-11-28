/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/sharedBoltTx__bucket.lean`. Lean-first (no Rocq
counterpart): `baseReadTx.UnsafeRange`'s cache lookup before etcd-io/etcd#22215 moved it here (the
lock now released between the lookup's `Lock` and the caller's).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.sharedBoltTx__bucket
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotBboltRead
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.sharedBoltTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.sharedBoltTx__unlock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.sharedBoltTx.bucket.wp_proof
    (hBucket : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hlock : backend.sharedBoltTx.lock.spec (GF := GF) (hG := hG))
    (hunlock : backend.sharedBoltTx.unlock.spec (GF := GF) (hG := hG)) :
    backend.sharedBoltTx.bucket.spec (GF := GF) (hG := hG) := by
  replace hBucket := bbolt.kvGlue_Tx__Bucket_kvr hBucket
  intro γ P st dq rtx D q cm tm bk bi HP Hhas
  wp_start as ⟨Hrtx, Hcm, #Htm, Hown, #Hg, Hlive, #Hintv, #Hbk⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  unfold isBucket
  icases Hbk with ⟨%bo, %hbo, #Hid, #Hname, #-⟩
  subst hbo
  wp_auto
  wp_apply Hid
  -- the buckets cache, under `txMu.RLock()`
  wp_apply sync.RWMutex.wp_RLock $$ [$Hown] as ⟨Hrl, Hta⟩
  try unfold tmTok
  imod intv_borrow γ P rtx cm D sync.rfrac ⊤ (by solve_ndisj) $$ [$Hintv $Hta]
    with ⟨%M, HM, #Hf⟩
  wp_apply wp_map_lookup2 $$ HM as HM
  imod intv_return γ P rtx cm D sync.rfrac M ⊤ (by solve_ndisj) $$ [$Hintv $HM $Hf] with Hta
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl Hta] as Hown
  · iframe
  wp_if_destruct
  · -- in the cache
    have hsome : ∃ bk0, M.lookup bi.id = some bk0 := by
      cases h : M.lookup bi.id with
      | none => rw [show M !! bi.id = M.lookup bi.id from rfl, h] at Hif; simp at Hif
      | some bk0 => exact ⟨bk0, rfl⟩
    obtain ⟨bk0, hbk0⟩ := hsome
    ihave #Hbf := cmFacts_lookup γ P rtx D M bi bk0 HP Hhas hbk0 $$ Hf
    rw [show M !! bi.id = M.lookup bi.id from rfl, hbk0, Option.getD_some]
    iapply HΦ
    iframe; iframe #

  · -- not cached: `st.lock()`, the bucket from the transaction, cached, `st.unlock()`
    wp_apply (hlock st tm _) $$ [$Htm $Hg] as ⟨Hwl, Hta⟩
    try unfold tmTok
    try wp_auto
    wp_apply Hname as %sn #Hsn
    wp_apply (hBucket rtx γ.db q D) $$ [$Hlive $Hsn] as %bkv ⟨Hlive, -, #Hbf⟩
    imod intv_borrow γ P rtx cm D 1 ⊤ (by solve_ndisj) $$ [$Hintv $Hta]
      with ⟨%M', HM, #Hf'⟩
    wp_apply +noauto wp_mapInsert $$ HM as HM
    ihave #Hf'' := cmFacts_insert γ P rtx D M' bi bkv Hhas $$ [Hf' Hbf]
    · iframe #; unfold bktFact; iexact Hbf
    imod intv_return γ P rtx cm D 1 _ ⊤ (by solve_ndisj) $$ [$Hintv $HM $Hf''] with Hta
    try wp_auto
    wp_apply (hunlock st tm _) $$ [$Htm $Hwl Hta]
    · try unfold tmTok
      iframe
    try wp_auto
    iapply HΦ
    iframe
    unfold bktFact; iexact Hbf

end proof

end EtcdGrove
end Perennial
