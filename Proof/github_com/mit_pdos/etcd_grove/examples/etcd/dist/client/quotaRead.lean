/-
Lean-first (no Rocq counterpart).

# `quotaRead` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaRead
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAllowed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVCallsDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaPure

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
theorem quotaRead.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_Get : client.kv.Get.specNS (GF := GF) (hG := hG))
    (wp_quotaAllowed : quotaAllowed.spec (GF := GF) (hG := hG)) :
    quotaRead.spec (GF := GF) (hG := hG) := by
  intro π Γ cl eps g σ₀ l0 ks pfx asl acked dq R hAs hpl hpne hpk
  wp_start as ⟨Hlt, #Hcl, #Hinv, #Hl0, #Hks, Hasl, HR, HRw⟩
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
  ihave #Hopts' := optsAt_res _ _ iprop(True) $$ Hopts
  (try wp_auto)
  ihave #Hau := quReadAu Γ.kv g σ₀ l0 ks $$ [Hinv Hl0 Hks]
  · iframe #
  obtain ⟨hgp, hgt, hser, hsort, hval, hrev, hsz⟩ := quGet_ok pfx hpl hpne
  wp_apply (wp_Get api Γ.kv ctx cd pfx _ [withPrefixM] iprop(True) (quReadQ g σ₀ l0 ks)) $$ [Hlt]
    as %resp %err ⟨Hlt, -, Hget⟩
  · iframe Hlt
    iframe #
    isplitl []
    · itrivial
    isplitl []
    · rw [hsort]; iapply sortNamesIf_false
    isplitl []
    · ipureintro; exact ⟨hgp, hgt, hval⟩
    isplitl []
    · imodintro
      iright
      isplitl []
      · ipureintro; exact hser
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      iexact Hau
    ipureintro; exact hsz
  (try wp_auto)
  icases Hget with (⟨%Hgerr, %m, %σ, #Hm, #HQ, %Hsel⟩ | ⟨%Hgfail, #Hke, #Hnse⟩)
  rotate_left
  · obtain ⟨Hgerr, -⟩ := Hgfail
    cases err with
    | nil => exact absurd rfl Hgerr
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_quotaAllowed _ $$ []
    · iframe #
      iright
      iunfold quErr
      iunfold kvErr at Hke
      icases Hke with ⟨-, #Hst, -⟩
      iframe #
      ipureintro; exact Hgerr
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hasl HR
    ileft; ipureintro; rfl
  subst Hgerr
  have hser2 : (opGetModel pfx [withPrefixM]).base.serializable = false := by simpa [rangeWireOf] using hser
  isimp only [hser2, Bool.false_eq_true, ↓reduceIte] at HQ
  ihave #HQ2 := intuitionistically_elim $$ HQ
  have hview : m.kvs = quSel pfx σ := quGet_sel pfx hpne σ m.kvs m.more Hsel.2.1
  iapply fupd_wp
  imod HRw $$ %σ HQ HR with ⟨HR, %Hak⟩
  imodintro
  ihave ⟨%hl1, %hext, %hsized, -⟩ : ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ (∀ x ∈ σ.kvs, quSized x.value) ∧
      ∀ k ∈ ks, ¬ quFill <+: k → quHas σ.kvs k⌝ $$ []
  · iunfold quReadQ at HQ; icases HQ with ⟨-, %h⟩; ipureintro; exact h
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := w64) go.string go.int) as %mr Hmr
  (try wp_auto)
  ihave #Hm' := Hm
  iunfold rangeRespMsg at Hm'
  icases Hm' with ⟨%Hnn, %h, %sl, %ps, -, -, #Hkvf, #Hsl, #Hkvs, -, -⟩
  iunfold txn.kvsIs at Hkvs
  icases Hkvs with ⟨%Hplen, #Hall⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  ihave %Hall_ := ownSlice_len _ _ _ $$ Hasl
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  -- `size[string(kv.Key)] = len(kv.Value)`, of every key-value read
  ihave IR : (∃ (t : Nat) (kvp : Loc) (mm : GMap GoString w64), "i" ∷ i_ptr ↦ W64 (t : Int) ∗ "kv" ∷ kv_ptr ↦ kvp ∗
      "Hmr" ∷ mr ↦$ mm ∗
      "%Ht" ∷ ⌜t ≤ m.kvs.length ∧ ∀ x ∈ m.kvs.take t, mm !! x.key = some (W64 16384)⌝ : IProp GF) $$ [i kv Hmr]
  · iexists 0, _, _
    simp only [named]
    iframe
    ipureintro; exact ⟨Nat.zero_le _, by simp⟩
  wp_for IR
  by_cases ht : t < m.kvs.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨x, hx⟩ : ∃ x, m.kvs[t]? = some x := ⟨_, List.getElem?_eq_getElem ht⟩
    obtain ⟨p, hp⟩ : ∃ p, ps[t]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hx := Hall $$ %t %p %x %hp %hx
    have hxs : x.value.length = 16384 := hsized x (by
      have := List.mem_of_getElem? hx
      rw [hview] at this
      exact (List.mem_filter.1 this).1)
    wp_apply wp_load_slice_index sl (sint.Z (W64 (t : Int))) ps DFrac.discard p h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact hp
    (try wp_auto)
    iunfold txn.kvIs at Hx
    icases Hx with ⟨%kSl, %vSl, #HkF, #HkS, -, -, -, #HvF, #HvS, -, %Hpnn⟩
    ihave %Hvl := ownSlice_len _ _ _ $$ HvS
    (try wp_auto)
    wp_apply wp_bytes_to_string kSl x.key DFrac.discard $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (wp_mapInsert go.string mr _ x.key vSl.len) $$ [$Hmr] as Hmr
    (try wp_auto)
    have hvl : vSl.len = W64 16384 := by have := Hvl.1; have := Hvl.2; word
    rw [hvl]
    wp_for_post
    iframe
    iexists t+1, _, _
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    simp only [named]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    intro y hy
    rw [List.take_add_one, hx] at hy
    simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
    by_cases hyx : x.key = y.key
    · rw [← hyx, GMap.lookup_insert]
    · rcases hy with hy | hy
      · rw [GMap.lookup_insert_ne _ _ hyx]; exact Ht.2 y hy
      · subst hy; exact absurd rfl hyx
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z sl.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
  (try wp_auto)
  have hsize : ∀ k ∈ acked, mm !! k = some (W64 16384) := by
    intro k hk
    obtain ⟨x, hx, hxk⟩ := Hak k hk
    have hxm : x ∈ m.kvs := by
      rw [hview]; exact List.mem_filter.2 ⟨hx, by rw [hxk]; exact decide_eq_true (hpk k hk)⟩
    rw [← hxk]
    exact Ht.2 x (by rw [List.take_of_length_le (by omega)]; exact hxm)
  (try wp_auto)
  rename Loc => j_ptr
  irename : (j_ptr ↦ W64 0 : IProp GF) => jj
  ihave IA : (∃ (t : Nat) (k : GoString), "jj" ∷ j_ptr ↦ W64 (t : Int) ∗ "key" ∷ key_ptr ↦ k ∗
      "Hmr" ∷ mr ↦$ mm ∗ "Hasl" ∷ asl ↦*{dq} acked ∗ "%Hu" ∷ ⌜t ≤ acked.length⌝ : IProp GF) $$ [jj key Hmr Hasl]
  · iexists 0, _
    simp only [named]
    iframe
    ipureintro; omega
  wp_for IA
  rename_i t
  by_cases ht : t < acked.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z asl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨k0, hk0⟩ : ∃ x, acked[t]? = some x := ⟨_, List.getElem?_eq_getElem ht⟩
    wp_apply wp_load_slice_index asl (sint.Z (W64 (t : Int))) acked dq k0 h0 $$ [Hasl] as Hasl
    · iframe Hasl; ipureintro; rw [hst]; exact hk0
    (try wp_auto)
    wp_apply wp_map_lookup1 $$ [Hmr] as Hmr
    · iframe Hmr
    rw [hsize k0 (List.mem_of_getElem? hk0)]
    simp only [Option.getD_some]
    (try wp_auto)
    wp_for_post
    iframe
    iexists t+1, _
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    simp only [named]
    iframe
    ipureintro; omega
  have hexit2 : ¬ sint.Z (W64 (t : Int)) < sint.Z asl.len := by word
  simp only [hexit2, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hasl HR
  iright
  iexists m, σ
  iframe Hm HQ2
  ipureintro
  exact ⟨Hnn, hview, Hsel.2.2.2.1, Hsel.2.2.2.2.1⟩

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
