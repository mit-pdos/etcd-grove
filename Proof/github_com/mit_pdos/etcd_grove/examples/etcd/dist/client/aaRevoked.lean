/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaRevoked.lean`: each request through
`aaReq`, its closure over `KV_PutOn_dist`/`KV_GetOn_dist` at the session's lower bound; a success refuted
(`aaSess_write_refused`, `aaSess_read_refused`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaRevoked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPutOnDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVGetOnDist
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkCalls
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem aa_put_ok [GooseExts] (key : GoString) :
    ¬ (opPutModel key go!"v" []).putPanics ∧ (opPutModel key go!"v" []).t = W64 2 ∧
      ((putWireOf (opPutModel key go!"v" [])).leaseID = W64 0 ∨ False) := by
  refine ⟨?_, ?_, Or.inl ?_⟩ <;>
    simp [OpFull.putPanics, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero, putWireOf]

theorem aa_get_ok [GooseExts] :
    (¬ opGetPanics [withRangeM go!"au0"] ∧ (opGetModel go!"au/" [withRangeM go!"au0"]).t = W64 1 ∧
      (rangeWireOf (opGetModel go!"au/" [withRangeM go!"au0"])).base.serializable = false) ∧
    (opGetModel go!"au/" [withRangeM go!"au0"]).base.sortSet = false ∧
    opSizeOk (opGetModel go!"au/" [withRangeM go!"au0"]) := by
  refine ⟨⟨by simp [opGetPanics, opFold, withRangeM, OpFull.newOp, OpModel.zero], rfl, ?_⟩, rfl, ?_⟩
  · rfl
  · exact opSizeOk_opGetModel (K := 2 ^ 28) (E := 2 ^ 28) (V := 0)
      (optsKeep_cons (withRangeM_keep (by decide)) (optsKeep_nil _ _ _)) (by decide) (by decide)

set_option maxHeartbeats 3200000 in
theorem aaRevoked.wp_proof
    (wp_aaReq : aaReq.spec (GF := GF) (hG := hG))
    (wp_WithRange : WithRange.spec (GF := GF) (hG := hG))
    (wp_Put : KV_PutOn_dist.spec (GF := GF) (hG := hG))
    (wp_Get : KV_GetOn_dist.spec (GF := GF) (hG := hG)) :
    aaRevoked.spec (GF := GF) (hG := hG) := by
  intro π _ _ _ cl addr who step key V Γ cfg γR γp γf k Lc hAs hauth hlog hkey hshut
  wp_start as ⟨Hlt, #Hu, #Hms, #Hkv, Hs⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%api, #Huc⟩ := userClientAt_of_userCli cl addr V cfg Γ $$ [Hu Hms]
  · iframe #
  ihave #Huc' := Huc
  iunfold etcd_dist.authd.userClientAt at Huc'
  icases Huc' with ⟨#Hkc, -⟩
  iunfold etcd_dist.kvClientAt at Hkc
  icases Hkc with ⟨-, -, #Hkvf, -⟩
  icases (aaSess_lb2 Γ γR γp γf k Lc) $$ Hs with ⟨Hs, #HLc⟩
  wp_auto
  ipersist cli
  ipersist key
  -- the Put
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc)
      (fun err => iprop(aaSess Γ γR γp γf k Lc ∗ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hs]
    as %ok ⟨Hlt, %err, ⟨Hs, %He⟩, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Put_unfold.method_unfold]
    wp_pures
    wp_auto
    iapply wp_fupd
    wp_apply (wp_Put cl api [addr] V Γ cfg γR Lc ctx cd none _ go!"v" slice.nil []
        (fun _ => iprop(True)) hauth hlog (outTokOk_none _)) $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitl []
      · iapply optsAt_nil
      isplitl []
      · ipureintro
        have h := aa_put_ok (go!"au/" ++ key)
        exact ⟨h.1, h.2.1, Or.inl (h.2.2.elim id False.elim)⟩
      isplitl []
      · iapply aaKV_writeAuD
        iexact Hkv
      ipureintro
      exact opSizeOk_opPutModel (K := 2 ^ 28) (E := 0) (V := 2 ^ 28) (optsKeep_nil _ _ _)
        (by simp; omega) (by decide) (by decide)
    icases Hr with (⟨%He, %m, %σ, -, -, -, #Hck⟩ | %He)
    · imod (aaSess_write_refused [addr] Γ γR γp γf k Lc (principalOf cfg) _ hshut) $$ Hs Hck with %Hf
      exact Hf.elim
    · imodintro
      iapply HΦ
      iframe Hlt Hs
      ipureintro; exact He.1
  have hok : ok = false := by
    cases ok
    · rfl
    · exact absurd (Hok.1 rfl) He
  subst hok
  wp_auto
  -- the Get
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc)
      (fun err => iprop(aaSess Γ γR γp γf k Lc ∗ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hs]
    as %ok ⟨Hlt, %err, ⟨Hs, %He⟩, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply wp_WithRange as %f1 #Hf1
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %osl ⟨Hosl, -⟩
    ipersist Hosl
    ihave #Hopts := etcd_auth.optsAt_one (GF := GF) _ f1 (withRangeM go!"au0") $$ [Hosl Hf1]
    · iframe #
    (try wp_auto)
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
    wp_pures
    wp_auto
    ihave Hres := optsAt_res _ [withRangeM go!"au0"] iprop(True) $$ Hopts
    iapply wp_fupd
    wp_apply (wp_Get cl api [addr] V Γ cfg γR Lc ctx cd none go!"au/" _ [withRangeM go!"au0"] iprop(True)
        (fun _ => iprop(True)) hauth hlog (outTokOk_none _)) $$ [$Hlt $Hres] as %resp %e ⟨Hlt, -, Hr⟩
    · iframe #
      isplitl []
      · itrivial
      rw [aa_get_ok.2.1]
      isplitl []
      · iapply sortNamesIf_false
      isplitl []
      · ipureintro; exact aa_get_ok.1
      isplitl []
      · iintro !>
        ileft
        ipureintro; rfl
      ipureintro; exact aa_get_ok.2.2
    icases Hr with (⟨%He, %m, %σ, -, -, -, Hck⟩ | %He)
    · imod (aaSess_read_refused [addr] Γ γR γp γf k Lc (principalOf cfg) _ hshut) $$ Hs Hck with %Hf
      exact Hf.elim
    · imodintro
      iapply HΦ
      iframe Hlt Hs
      ipureintro; exact He.1
  have hok : ok = false := by
    cases ok
    · rfl
    · exact absurd (Hok.1 rfl) He
  subst hok
  wp_auto
  iapply HΦ
  iframe Hlt Hs

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
