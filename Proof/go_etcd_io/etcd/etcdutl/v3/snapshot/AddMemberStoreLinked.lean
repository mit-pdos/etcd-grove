/- The restore cluster is still private. Persist a clone of an existing
member and replace its pointer in the map without changing the value. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.OwnedMutex
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SaveMemberStoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.FirstCallee

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- The member's fields back into `memberAt m 1 mm`. -/
local macro "fold_member" : tactic => `(tactic| (
  ihave Hm : membership.memberAt m 1 mm $$ [Hid Hpu Hil Hnm Hcu Hpus Hcus]
  · iunfold membership.memberAt
    isplitr; (ipureintro; exact Hmnn)
    iexists pu, cu; iframe; try (ipureintro; exact Hpn)))

set_option hygiene false in
/-- `memberAt m 1 mm` opened into its fields. -/
local macro "open_member" : tactic => `(tactic| (
  iunfold membership.memberAt at Hm
  icases Hm with ⟨-, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus, %Hpn⟩))

set_option hygiene false in
/-- A log line of the added member: the field strings, the slice literal, `Info`. -/
local macro "log_line" : tactic => `(tactic| (
  repeat' (first_callee
    | "String" => (wp_apply wp_IDStr _ _ _ $$ [Hid] as %_ ⟨Hid, -⟩; iframe #; iexact Hid)
    | "String" => (wp_apply wp_IDStr $$ [] as %_ ⟨-, -⟩; iframe #)
    | "zap.String" => (wp_apply wp_String as %_ -)
    | "zap.Strings" => (wp_apply wp_Strings as %_ -)
    | "zap.Bool" => (wp_apply wp_Bool as %_ -)
    | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
       iintro %_ ⟨-, -⟩)
    | "Info" => (wp_apply wp_Info $$ []; iexact Hlgnn)
    | wp_auto)))

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

set_option maxHeartbeats 1800000 in
theorem membership.RaftCluster.AddMember.wp_proofOwned
    (c : Loc) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (m : Loc)
    (mm : apply.MemberM) (dqb : DFrac) (lg : Loc) (cid lid : w64)
    (bi : GoInterfaceOk) (Ps Qs : IProp GF) (hold : mem !! mm.id = some mm) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms mem ∗ membership.memberAt m 1 mm ∗
       membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗ membership.rcCidAddr c ↦□ cid ∗
       membership.rcLocalIDAddr c ↦□ lid ∗ membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
       membership.beSaveOk bi m mm Ps Qs ∗ Ps }}
      (App (App (Val (c @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
        go!"AddMember")) (Val #m)) (Val #true))
    {{ RET #(); membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 (ms.insert mm.id m) mem ∗
       membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗ Qs }} := by
  have wp_IDStr := types.ID.wp_String_ptr (GF := GF) (hG := hG)
  have wp_Info := zap.Logger.wp_Info (GF := GF) (hG := hG)
  have wp_String := zap.wp_String (GF := GF) (hG := hG)
  have wp_Strings := zap.wp_Strings (GF := GF) (hG := hG)
  have wp_Bool := zap.wp_Bool (GF := GF) (hG := hG)
  have heq : mem.insert mm.id mm = mem := by
    apply GMap.ext
    intro k
    by_cases h : mm.id = k
    · subst k; rw [GMap.lookup_insert, hold]
    · rw [GMap.lookup_insert_ne _ _ h]
  wp_start as ⟨Hmu, Hmem, Hm, #Hlg, #Hlgnn, #Hcid, #Hlid, Hbe, #Hsave, HPs⟩
  ihave %Hmnn := (show membership.memberAt (GF := GF) m 1 mm ⊢ ⌜m ≠ null⌝ by
    unfold membership.memberAt; iintro ⟨%H, -⟩; ipureintro; exact H) $$ Hm
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock_owned $$ [$Hmu] as Hmu
  open_member
  try wp_auto
  wp_if_destruct
  focus
    fold_member
    wp_apply membership.wp_setIsLearnerMetric $$ [Hm] as Hm
    · iframe
    open_member
  all_goals
    iunfold membership.beSaveOk at Hsave
    try wp_auto
    fold_member
    wp_bind (App (Val #(methods bi.ty go!"MustSaveMemberToBackend" bi.v)) (Val #m))
    iapply Hsave $$ [HPs Hm]
    · iframe
    inext
    iintro ⟨HQs, Hm⟩
    open_member
    iunfold membership.memAt at Hmem
    icases Hmem with ⟨%mp, Hmf, Hmap, %Hdom, Hmems⟩
    try wp_auto
    wp_apply wp_mapInsert $$ [Hmap] as Hmap
    · iframe Hmap
    try wp_auto
    wp_apply membership.RaftCluster.wp_updateMembershipMetric $$ [$Hlid]
    try wp_auto
    log_line
    fold_member
    have Hdom' := membership.memDom_insert ms mem mm.id m mm Hdom
    ihave Hmem : membership.memAt c 1 (GMap.insert mm.id m ms) (GMap.insert mm.id mm mem)
      $$ [Hmf Hmap Hmems Hm]
    · iunfold membership.memAt
      iexists mp
      iframe Hmf Hmap
      isplitr
      · ipureintro; exact Hdom'
      iapply membership.memMembers_insert $$ [Hmems Hm]
      iframe
    isimp only [heq] at Hmem
    iclear Hsave
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock_owned $$ [$Hmu] as Hmu
    try wp_auto
    iapply HΦ
    iframe

end proof
namespace restore
open backend _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- Re-adding a clone saves it in the fresh backend, leaving the in-memory
cluster's member values unchanged. The backend can then be closed. -/
theorem wp_addMemberStore (γ : BNames) (b mb c : Loc) (D : Data)
    (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (m : Loc)
    (mm : apply.MemberM) (dqb : DFrac) (lg : Loc) (cid lid : w64) (hold : mem !! mm.id = some mm) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
       membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms mem ∗ membership.memberAt m 1 mm ∗
       membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗ membership.rcCidAddr c ↦□ cid ∗
       membership.rcLocalIDAddr c ↦□ lid ∗ membership.rcBeAddr c ↦{dqb}
         (interface.mkOk (go.GoType.PointerType schema.membershipBackend.ty) #mb : GoInterface) ∗
       schema.mbF go!"be" mb ↦□ (interface.mkOk (go.GoType.PointerType backend.backend.ty)
         #b : GoInterface) ∗ isBackend γ trimP iprop(True) iprop(True) b ∗
       bOpen γ 1 ∗ plHook γ func.nil ∗ wbTok γ ∗ rbOwn γ D }}
      (App (App (Val (c @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
        go!"AddMember")) (Val #m)) (Val #true))
    {{ RET #(); membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 (ms.insert mm.id m) mem ∗
       membership.rcBeAddr c ↦{dqb}
         (interface.mkOk (go.GoType.PointerType schema.membershipBackend.ty) #mb : GoInterface) ∗
       bOpen γ 1 ∗ plHook γ func.nil ∗
       rbOwn γ (apply.bkPut D go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) }} := by
  iintro %Φ ⟨#Hpkg, #Hs, Hmu, Hmem, Hm, #Hlg, #Hok, #Hcid, #Hlid, Hbe, #Hmb, #HB, Ho, Hhk, Hwb, Hr⟩ HΦ
  let bi : GoInterfaceOk := ⟨go.GoType.PointerType schema.membershipBackend.ty, #mb⟩
  let Ps : IProp GF := iprop(bOpen γ 1 ∗ plHook γ func.nil ∗ wbTok γ ∗ rbOwn γ D)
  let Qs : IProp GF := iprop(bOpen γ 1 ∗ plHook γ func.nil ∗
    rbOwn γ (apply.bkPut D go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)))
  ihave #Hsave : membership.beSaveOk bi m mm Ps Qs $$ []
  · iunfold membership.beSaveOk
    iintro !> %Ψ !> ⟨⟨Ho, Hhk, Hwb, Hr⟩, Hm⟩ HΨ
    wp_apply wp_saveMemberStore γ b mb m D mm
      $$ [$Hs $Hmb $HB $Ho $Hhk $Hwb $Hr $Hm] as ⟨Ho, Hhk, Hr, Hm⟩
    iapply HΨ
    unfold Qs
    iframe
  wp_apply (membership.RaftCluster.AddMember.wp_proofOwned c ms mem m mm dqb lg cid lid bi Ps Qs hold)
    $$ [Hmu Hmem Hm Hbe Ho Hhk Hwb Hr] as ⟨Hmu, Hmem, Hbe, HQ⟩
  · unfold Ps bi
    iframe; iframe #
  iapply HΦ
  unfold Qs bi at *
  iframe

end restore
end EtcdGrove
end Perennial
