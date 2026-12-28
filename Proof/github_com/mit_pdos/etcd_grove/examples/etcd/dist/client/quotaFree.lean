/-
Lean-first (no Rocq counterpart).

# `quotaFree` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaFree
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAllowed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVCallsDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaPure
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCalls

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
attribute [-instance] pure_wp_slice_for_range
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 3200000 in
theorem quotaFree.wp_proof (R : Loc → GoString → IProp GF) [∀ mp ep, Persistent (R mp ep)]
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_Delete : client.kv.Delete.specNS (GF := GF) (hG := hG))
    (wp_Compact : client.kv.Compact.specNS (GF := GF) (hG := hG))
    (wp_quotaAllowed : quotaAllowed.spec (GF := GF) (hG := hG))
    (wp_Defragment : defragmentCall R) :
    quotaFree.spec R := by
  intro π Γ γr cl eps csl esl cs addrs dq g σ₀ o hAs hσ₀ hcret
  wp_start as ⟨Hlt, #Hcl, Hcsl, #Hesl, #Hcs, #Hkvi, #Hinv, #Hp, Ho⟩
  iunfold quCl at Hcl
  icases Hcl with ⟨%Hauth, %api, %mp, %V, #Hkc, -, -⟩
  ihave #Hns := isKvNS_of_kvClientAt cl api eps V Γ Hauth $$ Hkc
  ihave #HcliKV := kvClientAt_kv cl api eps V Γ $$ Hkc
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  wp_apply wp_WithPrefix as %f1 #Hf1
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  ihave #Hopts := optsAt_single (GF := GF) _ f1 withPrefixM $$ [Hosl Hf1]
  · iframe #
  (try wp_auto)
  ihave Hau := quDelAu Γ.kv g σ₀ o $$ [Ho]
  · iframe #; iexact Ho
  obtain ⟨hdp, hdt, hsz⟩ := quDel_ok
  wp_apply (wp_Delete api Γ.kv ctx cd quFill _ [withPrefixM]
      (fun σ => match o with | some σ1 => quDelQ g σ₀ σ1 σ | none => quDelLb g σ₀ σ)) $$ [Hlt Hau]
    as %resp %err ⟨Hlt, Hdel⟩
  · iframe Hlt
    iframe #
    isplitl []
    · ipureintro; exact ⟨hdp, hdt⟩
    isplitl [Hau]
    · iunfold kvOpAu1, kvAu1 at Hau
      iExactEq Hau; rfl
    ipureintro; exact hsz
  (try wp_auto)
  icases Hdel with (⟨%Herr, %m, %σ, Hm, HQ, %Hd⟩ | ⟨%Hfail, #Hke, #Hnse⟩)
  rotate_left
  · obtain ⟨Herr, -⟩ := Hfail
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_quotaAllowed _ $$ []
    · iframe #
      iright
      iunfold quErr
      iunfold kvErr at Hke
      icases Hke with ⟨-, #Hst, -⟩
      iframe #
      ipureintro; exact Herr
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hcsl
    ileft; ipureintro; rfl
  subst Herr
  iapply fupd_wp
  imod client.delRespMsgK_persist _ _ $$ Hm with #Hm
  ihave ⟨#Hlb, HQ⟩ : (quDelLb g σ₀ σ ∗
      (match o with | some σ1 => quDelQ g σ₀ σ1 σ | none => quDelLb g σ₀ σ) : IProp GF) $$ [HQ]
  · cases o with
    | none =>
      isimp only at HQ
      icases HQ with #HQ
      simp only
      iframe HQ
    | some σ1 =>
      isimp only at HQ
      iunfold quDelQ at HQ
      icases HQ with ⟨#H, HQ⟩
      simp only
      iunfold quDelQ
      iframe H HQ
  imod quDel_reached γr Γ.kv g σ₀ σ hσ₀ $$ [] with #Hrv
  · iframe #
  imodintro
  ihave %hext : ⌜KVExt σ₀ σ⌝ $$ []
  · iunfold quDelLb at Hlb; icases Hlb with ⟨-, %h⟩; ipureintro; exact h
  have hge : 1 ≤ (kvOpStep (.deleteRange quDelOp) σ).rev := Nat.le_trans hσ₀.2.2 (quDel_ext hext).rev_le
  have hle : (kvOpStep (.deleteRange quDelOp) σ).rev ≤ σ.rev + 1 := by
    rw [(quDel_step σ).2.2.2.1]; split <;> omega
  obtain ⟨hdeleted, -, hrevm, hfit, -, -⟩ := Hd
  have hfit' := hfit.lt
  have hrevZ : sint.Z m.hdr.revision = ((kvOpStep (.deleteRange quDelOp) σ).rev : Int) := by
    rw [hrevm]
    generalize (kvOpStep (.deleteRange quDelOp) σ).rev = n at hle ⊢
    word
  ihave #Hm' := Hm
  iunfold delRespMsg at Hm'
  icases Hm' with ⟨%Hnn, %h, %psl, %pps, #Hh, #Hhf, -⟩
  iunfold hdrFull at Hhf
  icases Hhf with ⟨%Hhn, -, -, #HrevF, -, -⟩
  (try wp_auto)
  wp_apply (wp_Compact api Γ.kv ctx cd m.hdr.revision (by rw [hrevZ]; omega)) $$ [$Hlt] as %cresp %cerr ⟨Hlt, Hc⟩
  · iframe #
    rw [hcret, hrevZ]
    iExactEq Hrv
    simp
  (try wp_auto)
  wp_apply wp_quotaAllowed cerr $$ [Hc]
  · iframe #
    icases Hc with (⟨%Hce0, -⟩ | ⟨%Hcf, #Hke, #Hnse⟩)
    · ileft; ipureintro; exact Hce0
    · iright
      iunfold quErr
      iunfold kvErr at Hke
      icases Hke with ⟨-, #Hst, -⟩
      iframe #
      ipureintro; exact Hcf.1
  (try wp_auto)
  ihave %Hel := ownSlice_len _ _ _ $$ Hesl
  ihave %Hcl2 := ownSlice_len _ _ _ $$ Hcsl
  ihave %Hl2 := BigSepL2.bigSepL2_length (Φ := fun _ c a => quMem (GF := GF) R Γ c a) $$ Hcs
  unfold slice.forRange
  (try wp_auto)
  rename Loc => j_ptr
  irename : (j_ptr ↦ W64 0 : IProp GF) => jj
  ihave IA : (∃ (t : Nat) (iv : w64) (k : GoString), "jj" ∷ j_ptr ↦ W64 (t : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
      "ep" ∷ ep_ptr ↦ k ∗ "Hlt" ∷ levelTok 0 ∗ "Hcsl" ∷ csl ↦*{dq} cs ∗ "%Hu" ∷ ⌜t ≤ addrs.length⌝ : IProp GF)
      $$ [jj i ep Hlt Hcsl]
  · iexists 0, _, _
    simp only [named]
    iframe
    ipureintro; omega
  wp_for IA
  by_cases ht : t < addrs.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z esl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨a0, ha0⟩ : ∃ x, addrs[t]? = some x := ⟨_, List.getElem?_eq_getElem ht⟩
    obtain ⟨c0, hc0⟩ : ∃ x, cs[t]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply wp_load_slice_index esl (sint.Z (W64 (t : Int))) addrs DFrac.discard a0 h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact ha0
    ihave #Hc0 := BigSepL2.bigSepL2_lookup (Φ := fun _ c a => quMem (GF := GF) R Γ c a) hc0 ha0 $$ Hcs
    iunfold quMem at Hc0
    icases Hc0 with ⟨-, #Hmc⟩
    iunfold maintClient at Hmc
    icases Hmc with ⟨%mpi, #Hmf, #HRm⟩
    (try wp_auto)
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %dctx %dcd %dcancel ⟨#Hdcancel, #Hdctx, #Hdce, -⟩
    (try wp_auto)
    have hcc : sint.Z (W64 (t : Int)) < sint.Z csl.len := by word
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index csl (sint.Z (W64 (t : Int))) cs dq c0 h0 $$ [Hcsl] as Hcsl
    · iframe Hcsl; ipureintro; rw [hst]; exact hc0
    (try wp_auto)
    wp_apply (wp_Defragment mpi a0 dctx dcd) $$ [$Hlt] as %dresp %derr Hlt
    · iframe #
    (try wp_auto)
    wp_apply Hdcancel
    (try wp_auto)
    wp_for_post
    iframe
    iexists t+1, _, _
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    simp only [named]
    iframe
    ipureintro; omega
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z esl.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hcsl
  iright
  iexists m, σ
  iframe Hm
  isplitl []
  · ipureintro; exact Hnn
  isplitl [HQ]
  · cases o <;> (isimp only at HQ; simp only; iexact HQ)
  ipureintro
  refine ⟨?_, hrevm, hfit⟩
  rw [hdeleted, show deleteWireOf (opDeleteModel quFill [withPrefixM]) = quDelOp from rfl, quDel_range]

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
