/-
Lean-first (no Rocq counterpart).

# `quotaRefused` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaRefused
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaTxn
public import Spec.errors.IsStatusErr
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar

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

/-- The two writes. -/
abbrev quWrites : List GoFunc := [functions client.quotaPut [], functions client.quotaTxn []]

set_option maxHeartbeats 1600000 in
theorem quotaRefused.wp_proof (R : Loc → GoString → IProp GF) [∀ mp ep, Persistent (R mp ep)]
    (wp_quotaPut : quotaPut.spec (GF := GF) (hG := hG))
    (wp_quotaTxn : quotaTxn.spec (GF := GF) (hG := hG))
    (wp_Is : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    quotaRefused.spec R := by
  intro π Γ csl cs addrs dq g σ₀ hAs
  wp_start as ⟨Hlt, Hcsl, #Hcs, #Hinv, Ht, #Hp1⟩
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  icases errNoSpace_of_init $$ Hrpc with ⟨%x, #Hx, %Hd⟩
  ihave #Htd : descIs (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x) noSpaceDesc $$ []
  · iapply descIs_etcdError_of x noSpaceDesc Hd
  ihave %Hlen := ownSlice_len _ _ _ $$ Hcsl
  ihave %Hl2 := BigSepL2.bigSepL2_length (Φ := fun _ c a => quMem (GF := GF) R Γ c a) $$ Hcs
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  ihave IO : (∃ (t : Nat) (c : Loc) (nv : w64), "i" ∷ i_ptr ↦ W64 (t : Int) ∗ "cli" ∷ cli_ptr ↦ c ∗ "n" ∷ n_ptr ↦ nv ∗
      "Hlt" ∷ levelTok 0 ∗ "Hcsl" ∷ csl ↦*{dq} cs ∗ "Ht" ∷ ghostVar g.t 1 () ∗ "%Ht" ∷ ⌜t ≤ cs.length⌝ : IProp GF)
      $$ [i cli n Hlt Hcsl Ht]
  · iexists 0, _, _
    simp only [named]
    iframe
    ipureintro; omega
  wp_for IO
  by_cases ht : t < cs.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z csl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨c0, hc0⟩ : ∃ q, cs[t]? = some q := ⟨_, List.getElem?_eq_getElem ht⟩
    obtain ⟨a0, ha0⟩ : ∃ q, addrs[t]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply wp_load_slice_index csl (sint.Z (W64 (t : Int))) cs dq c0 h0 $$ [Hcsl] as Hcsl
    · iframe Hcsl; ipureintro; rw [hst]; exact hc0
    ihave #Hc0 := BigSepL2.bigSepL2_lookup (Φ := fun _ c a => quMem (GF := GF) R Γ c a) hc0 ha0 $$ Hcs
    iunfold quMem at Hc0
    icases Hc0 with ⟨#Hcl0, -⟩
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoFunc) (l := quWrites)
    try (isplitr; (ipureintro; rfl))
    iintro %wsl ⟨Hwsl, -⟩
    have hsz2 : ∀ ta tb a b, go.arrayLiteralSize
        [.KeyedElement none (.ElementExpression ta a), .KeyedElement none (.ElementExpression tb b)] = 2 :=
      fun _ _ _ _ => rfl
    simp only [hsz2]
    ipersist Hwsl
    (try wp_auto)
    rename Loc => j_ptr
    irename : (j_ptr ↦ W64 0 : IProp GF) => jj
    ihave II : (∃ (u : Nat) (w : GoFunc) (nv : w64), "jj" ∷ j_ptr ↦ W64 (u : Int) ∗ "write" ∷ write_ptr ↦ w ∗
        "n" ∷ n_ptr ↦ nv ∗ "Hlt" ∷ levelTok 0 ∗ "Ht" ∷ ghostVar g.t 1 () ∗ "%Hu" ∷ ⌜u ≤ 2⌝ : IProp GF)
        $$ [jj write n Hlt Ht]
    · iexists 0, _, _
      simp only [named]
      iframe
      ipureintro; omega
    wp_for II
    by_cases hu : u < 2
    · have hcu : sint.Z (W64 (u : Int)) < sint.Z (W64 2) := by word
      have h0u : 0 ≤ sint.Z (W64 (u : Int)) := by word
      have hsu : (sint.Z (W64 (u : Int))).toNat = u := by word
      simp only [hcu, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      (try simp only [h0u, hcu, _root_.and_self, ↓reduceIte])
      obtain ⟨fn, hfn, hspec⟩ : ∃ fn : GoString, quWrites[u]? = some (functions fn []) ∧
          quotaWriteSpec (GF := GF) (hG := hG) fn := by
        rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
        · exact ⟨_, rfl, wp_quotaPut⟩
        · exact ⟨_, rfl, wp_quotaTxn⟩
      wp_apply wp_load_slice_index (slice.mk wsl (W64 2) (W64 2)) (sint.Z (W64 (u : Int))) quWrites DFrac.discard _ h0u $$ [] as -
      · iframe #; ipureintro; rw [hsu]; exact hfn
      (try wp_auto)
      wp_apply (hspec Γ c0 [a0] g σ₀ 1 _ hAs (by decide)) $$ [$Hlt] as %err ⟨Hlt, Hout⟩
      · iframe #
      icases Hout with (⟨-, #HQ⟩ | ⟨%Hne, #Hst⟩)
      · iunfold quPutQ at HQ
        icases HQ with ⟨-, #H2⟩
        ihave #Hp2 := H2 $$ %(Nat.le_refl 1)
        iapply fupd_wp
        imod quPhase_absurd Γ.kv g σ₀ $$ [Ht] with %hf
        · iframe Ht; iframe #
        exact hf.elim
      · cases err with
        | nil => exact absurd rfl Hne
        | ok ei => ?_
        (try wp_auto)
        wp_apply (wp_Is _ _ none (Or.inl ⟨x, rfl⟩)) $$ [] as %b' -
        · iframe #
          iapply isDescs_none
        cases b' <;>
        · (try wp_auto)
          wp_for_post
          iframe
          iexists u+1, _, _
          rw [show W64 (u : Int) + W64 1 = W64 ((u + 1 : Nat) : Int) by word]
          simp only [named]
          iframe
          ipureintro; omega
    have hexit : ¬ sint.Z (W64 (u : Int)) < sint.Z (W64 2) := by word
    simp only [hexit, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_for_post
    iframe
    iexists t+1, _, _
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    simp only [named]
    iframe
    ipureintro; omega
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z csl.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true,
    show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
