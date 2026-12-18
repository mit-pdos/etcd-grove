/-
Proof of `Spec/.../schema/membershipBackend__DowngradeInfoFromBackend.lean`: `ReadTx`, `RLock` (the reader
slot), the idle-read law (`backend.rtHeld_rbOwnIn_idle`: the readers' `cluster` bucket is the idle part's, with
no `downgrade` key), `UnsafeRange` of one key (`backend.rtRange_single`: no entry, `kvsOutRd_nil`), `len(keys) == 0`
returns nil, the deferred `RUnlock`. The record's decoding (`json.Unmarshal`) is never reached. Lean-first
(recover-b5, 2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__DowngradeInfoFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeRange
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.IdleRead
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.membershipBackend.DowngradeInfoFromBackend.wp_proof
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.DowngradeInfoFromBackend.spec (GF := GF) (hG := hG) := by
  intro mb γ P W Pk Pr be qo r hRB hhas hnone
  wp_start as ⟨#Hbe, #HB, Ho, Htok, Hin, Hct⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bk, #HCl, -⟩, -, -, -, -, -,
    ⟨%skey, #Hkey, #Hkeyb⟩, -⟩
  ihave #Hbk : backend.isBucket bk mvcc.clusterBI $$ []
  · iapply schema.cluster_isBucket hID hName hSafe $$ [$Hpkg $HCl]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply +noauto (hRT γ P W Pk Pr be) $$ [$Hbpkg $HB] as %rt #Hrt
  (try wp_auto)
  wp_apply (hRL γ P W Pk Pr be rt qo) $$ [$Hbpkg $HB $Hrt $Htok $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold backend.rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  -- the readers' `cluster` bucket: the idle part's
  iapply fupd_wp
  imod (backend.rtHeldN_rbOwnIn_idle γ P be rtx rv go!"cluster" r ⟨_, hhas⟩ hRB ⊤
      (fun _ _ => CoPset.mem_full)) $$ [$Hh $Hin $Hct] with ⟨Hh, Hin, Hct, %Hrv⟩
  imodintro
  (try wp_auto)
  wp_apply (mvcc.rtUR_held (Pr := Pr) hUR γ P W Pk be rt rtx rv qo bk mvcc.clusterBI skey slice.nil
      go!"downgrade" [] DFrac.discard DFrac.discard (W64 0) (by simp)
      (Or.inl (by simp [backend.rangeLimit])) hhas) $$ [$Hbpkg $HB $Hrt $Hh $Ho $Hbk $Hkeyb $Hnil]
    as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases backend.rtHeldN_wf γ P be rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [backend.rtRange_single P rv mvcc.clusterBI go!"downgrade" (W64 0) hhas HrW]
  have hv : backend.vOf P rv mvcc.clusterBI.name go!"downgrade" = none := by
    show (backend.rvBkt P rv go!"cluster").lookup _ = _
    rw [Hrv]; exact hnone
  rw [hv]
  dsimp only
  iintro Hout
  iapply fupd_wp
  imod backend.kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨#Hk, #Hv⟩
  imodintro
  ihave %Hlen := ownSlice_len _ _ _ $$ Hk
  have hl0 : ks.len = W64 0 := by simp only [List.length_nil] at Hlen; word
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    ihave Hh := backend.rtHeld_intro γ P be rtx rv $$ Hh
    wp_apply (hRU γ P W Pk Pr be rt rtx rv) $$ [$Hbpkg $HB $Hrt $Hh] as Htok
    (try wp_auto)
    iapply HΦ
    iframe Ho Htok Hin Hct
  · exact absurd hl0 Hif

end proof

end EtcdGrove
end Perennial
