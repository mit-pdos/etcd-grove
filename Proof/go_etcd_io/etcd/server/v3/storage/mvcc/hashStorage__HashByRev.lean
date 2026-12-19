/-
The proof of `Spec/.../mvcc/hashStorage__HashByRev.lean` (#85, 2026-12-04): `hashMu` read-locked by
a slot borrowed from the hash storage's pool with the caller's level-0 token (given back after
`RUnlock`; 2026-12-05) over the stored hashes (`hashesR`); the store's reader from the caller's loan
(`readerLoan`), with a step's later credit; a hash stored for `rev ≠ 0` (fork fix 9e431751e:
`rev = 0`, the latest revision, never reads a stored hash): `hashMu` released,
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
  intro _ hp s γ rev T
  wp_start as ⟨#Hok, #Hst, #Hs, Htk0, HT, #Hloan⟩
  iunfold mvcc.readerLoan at Hloan
  ihave #Hok' := Hok
  iunfold mvcc.hashStorageOk at Hok'
  icases Hok' with ⟨%lg, -, -, -, Hpool⟩
  ihave Hpl := Hpool $$ %(ThreadBoundLe.le (GF := GF) (2 ^ 30))
  icases Hpl with ⟨%γp, #Hpl⟩
  wp_auto_lc 1
  -- a reader slot of `hashMu` from the pool, for the level-0 token
  imod threadPool.borrowL_lc mvcc.hashPoolN 0 γp _ ⊤ CoPset.subseteq_top $$ [$Hlc1 $Hpl $Htk0]
    with ⟨Hhm, Hln⟩
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$Hhm] as ⟨Hhl, HP⟩
  wp_auto_lc 2
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.hashesR hp γ.api sync.rfrac)) $$ Hlc2 HP with HP
  iunfold mvcc.hashesR at HP
  icases HP with ⟨%sl, %xs, Hf, Hsl, Hcap, #Hcache, %Hlen⟩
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
    · -- `rev = 0` (the latest revision): no stored hash is returned for it (fork fix 9e431751e)
      wp_for_post
      iframe
      iexists (j + 1), x
      have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
      rw [hw]
      iframe
      ipureintro; omega
    · wp_if_destruct
      · -- a stored hash for `rev`: `hashMu` released, `currentRev` read under `revMu`
        wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hhl Hf Hsl Hcap] as Hhm
        · inext
          iunfold mvcc.hashesR
          iexists sl, xs
          iframe Hcache
          iframe
          ipureintro; exact Hlen
        imod threadPool.giveBackL mvcc.hashPoolN 0 γp _ ⊤ CoPset.subseteq_top $$ [$Hpl $Hln $Hhm]
          with Htk0
        wp_auto_lc 1
        imod Hloan $$ [$Hlc1 $HT] with ⟨Hrd, Hback⟩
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
        ihave Hrd : mvcc.storeReaderC s γ $$ [HmuR HrevMuR HtkR]
        · iunfold mvcc.storeReaderC
          iframe
        imod Hback $$ Hrd with HT
        (try wp_auto)
        wp_for_post
        iapply HΦ
        iframe Htk0 HT
        iunfold mvcc.hashErrOk; ileft; ipureintro; rfl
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
      iframe Hcache
      iframe
      ipureintro; exact Hlen
    imod threadPool.giveBackL mvcc.hashPoolN 0 γp _ ⊤ CoPset.subseteq_top $$ [$Hpl $Hln $Hhm]
      with Htk0
    wp_auto_lc 1
    imod Hloan $$ [$Hlc1 $HT] with ⟨Hrd, Hback⟩
    wp_apply +noauto (hHBR s γ rev) $$ [$Hrd] as %h %cur %err ⟨Hrd, #Herr⟩
    · iframe #
    imod Hback $$ Hrd with HT
    (try wp_auto)
    iapply HΦ
    iframe Htk0 HT
    iexact Herr

end proof

end EtcdGrove
end Perennial
