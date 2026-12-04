/-
The proof of `Spec/.../mvcc/hashStorage__HashByRev.lean` (#85, 2026-12-04): `hashMu` read-locked by
the caller's slot over the stored hashes (`hashesR`); a hash stored for `rev`: `hashMu` released,
`currentRev` read under the store's `revMu` (the reader's slot, `revMuInv_currentRev_acc`); else
`hashMu` released and `store.hashByRev` (its spec, a hypothesis).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.hashStorage__HashByRev
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashByRevLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.hashStorage.HashByRev.wp_proof
    (hHBR : mvcc.store.hashByRev.spec (GF := GF) (hG := hG)) :
    mvcc.hashStorage.HashByRev.spec (GF := GF) (hG := hG) := by
  intro hp s γ rev
  wp_start as ⟨#Hok, #Hst, #Hs, Hhm, Hrd⟩
  wp_auto_lc 1
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$Hhm] as ⟨Hhl, HP⟩
  wp_auto_lc 2
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.hashesR hp sync.rfrac)) $$ Hlc2 HP with HP
  iunfold mvcc.hashesR at HP
  icases HP with ⟨%sl, %xs, Hf, Hsl, Hcap, %Hlen⟩
  wp_auto
  iclear Hlc1
  ihave %Hsl := ownSlice_len $$ Hsl
  ihave HI : (∃ (j : Nat) (hv : KeyValueHash), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "h" ∷ h_ptr ↦ hv ∗
      "%Hj" ∷ ⌜j ≤ xs.length⌝ : IProp GF) $$ [i h]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < xs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, xs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := KeyValueHash.ty) sl (sint.Z (W64 (j : Int))) xs _ x h0)
      $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsj]; exact hx
    (try wp_auto)
    wp_if_destruct
    · -- a stored hash for `rev`: `hashMu` released, `currentRev` read under `revMu`
      wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hhl Hf Hsl Hcap] as Hhm
      · inext
        iunfold mvcc.hashesR
        iexists sl, xs
        iframe
        ipureintro; exact Hlen
      wp_auto_lc 1
      iunfold mvcc.storeReaderC at Hrd
      iNamedSuffix Hrd "R"
      wp_apply +noauto sync.RWMutex.wp_RLock $$ [$HrevMuR] as ⟨Hrevl, HP⟩
      wp_auto_lc 2
      imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.revMuInv s γ sync.rfrac)) $$ Hlc2 HP with HP
      icases mvcc.revMuInv_currentRev_acc s γ sync.rfrac $$ HP with ⟨%cur, Hcur, Hback⟩
      (try wp_auto)
      ihave HP := Hback $$ Hcur
      wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hrevl HP] as HrevMuR
      · inext; iexact HP
      (try wp_auto)
      wp_for_post
      iapply HΦ
      iframe Hhm
      isplitl
      · iunfold mvcc.storeReaderC
        iframe
      · iunfold mvcc.hashErrOk; ileft; ipureintro; rfl
    · wp_for_post
      iframe
      iexists (j + 1), x
      have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
      rw [hw]
      iframe
      ipureintro; omega
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hhl Hf Hsl Hcap] as Hhm
    · inext
      iunfold mvcc.hashesR
      iexists sl, xs
      iframe
      ipureintro; exact Hlen
    (try wp_auto)
    wp_apply (hHBR s γ rev) $$ [$Hrd] as %h %cur %err ⟨Hrd, #Herr⟩
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe
    iexact Herr

end proof

end EtcdGrove
end Perennial
