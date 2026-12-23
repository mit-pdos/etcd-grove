module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.seedOne
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.storeKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.encodeV0
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.setItem
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.splitKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Calls
public import Perennial.Proof.context.Link
public import Proof.go_etcd_io.etcd.client.v3.ClientCallLaws

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem seedOne.wp_proof (wp_splitKey : splitKey.spec (GF := GF) (hG := hG))
    (wp_storeKey : storeKey.spec (GF := GF) (hG := hG))
    (wp_encodeV0 : encodeV0.spec (GF := GF) (hG := hG))
    (wp_setItem : setItem.spec (GF := GF) (hG := hG))
    (h_client_Put_st : client.client_Put_st.law (GF := GF) (hG := hG)) :
    seedOne.spec (GF := GF) (hG := hG) := by
  intro _ cl ms V γs s0 g k rv σ hAs hms hk hg
  wp_start as ⟨Hlt, #Hnc, #Hwo, #Hregs, #Hsi, Hs, #Hst⟩
  ihave ⟨%api, #Hkvf, #Hkvo⟩ := EtcdGrove.isNewClient_kv cl _ V $$ Hnc
  ihave #Hwo' := client.clientWriteOnce_api cl api _ $$ [Hkvf Hwo]
  · iframe #
  wp_auto
  wp_apply wp_splitKey
  (try wp_auto)
  have hsl := splitKeyL_length k
  wp_apply context.wp_Background
  imod client.background_ctx (GF := GF) hAs with ⟨%cd, #Hctx, #Hce⟩
  (try wp_auto)
  wp_apply wp_storeKey
  (try wp_auto)
  wp_apply wp_encodeV0 as %vsl Hvsl
  (try wp_auto)
  wp_apply wp_bytes_to_string vsl _ _ $$ [Hvsl] as Hvsl
  · iexact Hvsl
  (try wp_auto)
  imod (client.srvStart_alloc (GF := GF) ms) with #Hss
  ihave #Hidx := client.srvStart_idx ms $$ Hss
  ihave #Hnil := EtcdGrove.optsAt_nil (GF := GF)
  ihave Hau := seed_aus γs ms
      (seedOp k) σ
      $$ [Hs]
  · iframe Hsi Hs
  ihave #Hput := client.kvRegs_put ms $$ Hregs
  wp_apply (h_client_Put_st api ms context.backgroundCtxVal cd
      (go!"/registry" ++ storeKeyL k)
      (encodeWith tagV0 ⟨(splitKeyL k).1, (splitKeyL k).2, go!"", go!"x", go!"", go!"", 0, false⟩)
      slice.nil
      (fun σ' => iprop(ghostVar γs (1 : Qp).half (kvOpStep
        (seedOp k) σ) ∗
        ⌜σ' = σ⌝))
      (opSizeOk_opPutModel (K := 2 ^ 28) (E := 0) (V := 2 ^ 28) (optsKeep_nil _ _ _)
        (by simp [storeKeyL]; omega) (by simp [encodeWith, putF]; omega) (by decide)))
    $$ [$Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
  · iframe #
    iExactEq Hau; rfl
  icases Hout with (⟨%Herr, %m, %σ', #Hm, ⟨Hs, %Hσ'⟩, %Hrev⟩ | ⟨%Herr, -⟩)
  · subst Herr
    subst Hσ'
    iunfold putRespMsg at Hm
    icases Hm with ⟨%Hrn, %h, %pk, #Hhf, #Hh, #Hpk, -⟩
    iunfold hdrFull at Hh
    icases Hh with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    by_cases hrv : m.hdr.revision ≠ rv
    · rw [decide_eq_false hrv]
      wp_auto
      iapply HΦ
      iframe Hlt
      ileft
      ipureintro; rfl
    replace hrv := Decidable.not_not.1 hrv
    rw [decide_eq_true hrv]
    wp_auto
    iunfold storeOwn at Hst
    icases Hst with ⟨#Hits, %Hrv⟩
    wp_apply wp_setItem _ _ _ _ $$ [] as %out ⟨-, Hout, -⟩
    · iframe #
      ipureintro; exact hg
    imod ownSlice_persist _ _ _ $$ Hout with #Hout
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    isplitr
    · ipureintro; rfl
    isplitl [Hs]
    · iExactEq Hs; rfl
    isplitr
    · iunfold storeOwn
      simp only [seedItem]
      iframe Hout
    ipureintro; exact ⟨hrv ▸ Hrev.1, Hrev.2⟩
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      ileft
      ipureintro; rfl

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
