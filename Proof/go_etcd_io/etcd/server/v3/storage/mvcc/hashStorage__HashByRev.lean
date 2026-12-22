/-
The proof of `Spec/.../mvcc/hashStorage__HashByRev.lean` (#85, 2026-12-04): `hashMu` read-locked by
a slot borrowed from the hash storage's pool with the caller's level-0 token (given back after
`RUnlock`; 2026-12-05) over the stored hashes (`hashesR`); the store's reader from the caller's loan
(`readerLoan`), with a step's later credit; a hash stored for `rev ≠ 0` (fork fix 9e431751e:
`rev = 0`, the latest revision, never reads a stored hash): `hashMu` released,
`currentRev` read under the store's `revMu` (the reader's slot, `revMuInv_currentRev_cb`); else
`hashMu` released and `store.hashByRev` (its spec, a hypothesis).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashEvidence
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

/-- The callback is spent exactly once. A hit samples a bounded header under
revMu and keeps the certificate obtained under hashMu. A miss passes the
callback to the fresh read and returns its postcondition P. -/
theorem mvcc.hashStorage.HashByRev.wp_proofSample [ThreadBoundLe GF (2 ^ 30)]
    (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64) (T : IProp GF)
    (R : IProp GF) (F : KeyValueHash → mvcc.Log → Int → IProp GF)
    (P : KeyValueHash → w64 → GoInterface → IProp GF)
    (hit : ∀ h, R ∗ mvcc.api.storedHash γ.api h ⊢ mvcc.readCbC γ (F h))
    (hHBR :
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
          mvcc.isStore s γ ∗ mvcc.storeReaderC s γ ∗ R }}
        (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"hashByRev")) (Val #rev))
      {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
          mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err ∗ P h cur err }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        mvcc.hashStorageOk hp γ.api ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
        levelTok 0 ∗ T ∗ mvcc.readerLoan s γ T ∗ R }}
      (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
    {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
        levelTok 0 ∗ T ∗ mvcc.hashErrOk err ∗
        ((∃ (L : mvcc.Log) (c : Int), F h L c ∗ mvcc.api.storedHash γ.api h ∗
          ⌜rev ≠ W64 0 ∧ h.Revision' = rev ∧ err = GoInterface.nil ∧ sint.Z cur < L.length⌝) ∨
          P h cur err) }} := by
  wp_start as ⟨#Hok, #Hst, #Hs, Htk0, HT, #Hloan, Hcb⟩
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
        ihave #Hcert := mvcc.api.hashCache_lookup γ.api xs j x hx $$ Hcache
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
        ihave Hcb := hit x $$ [$Hcb $Hcert]
        imod mvcc.revMuInv_currentRev_cb s γ sync.rfrac (F x) $$ [$HP $Hcb]
          with ⟨%cur, %L, %cr, HF, %hu, Hcur, Hback⟩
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
        isplitr
        · iunfold mvcc.hashErrOk; ileft; ipureintro; rfl
        ileft
        iexists L, cr
        iframe HF Hcert
        ipureintro; exact ⟨by word, by word, rfl, hu⟩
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
    wp_apply +noauto hHBR $$ [$Hrd $Hcb] as %h %cur %err ⟨Hrd, #Herr, HP⟩
    · iframe #
    imod Hback $$ Hrd with HT
    (try wp_auto)
    iapply HΦ
    iframe Htk0 HT
    iframe Herr
    iright; iexact HP

/-- The real cache branch satisfies the same atomic read contract as the
fresh branch. The latter is the only callee premise here. -/
theorem mvcc.hashStorage.HashByRev.wp_answer [ThreadBoundLe GF (2 ^ 30)]
    (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64) (T : IProp GF)
    (Q : mvcc.api.MvccState → IProp GF)
    (hmiss :
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
          mvcc.isStore s γ ∗ mvcc.storeReaderC s γ ∗ mvcc.api.hashSampleAU γ Q }}
        (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"hashByRev")) (Val #rev))
      {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
          mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err ∗ mvcc.api.hashSamplePost Q rev h cur err }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        mvcc.hashStorageOk hp γ.api ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
        levelTok 0 ∗ T ∗ mvcc.readerLoan s γ T ∗ mvcc.api.hashSampleAU γ Q }}
      (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
    {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
        levelTok 0 ∗ T ∗ mvcc.hashErrOk err ∗ mvcc.api.hashSamplePost Q rev h cur err }} := by
  iintro %Φ ⟨#Hpkg, #Hok, #Hst, #Hs, Htk, HT, #Hloan, Hau⟩ HΦ
  ihave #Hs' := Hs
  iunfold mvcc.isStore at Hs'
  iNamed Hs'
  iapply (mvcc.hashStorage.HashByRev.wp_proofSample hp s γ rev T (mvcc.api.hashSampleAU γ Q)
    (fun h L c => iprop(∃ σ : mvcc.api.MvccState, Q σ ∗
      ⌜σ.log = L ∧ σ.crev = c ∧ mvcc.LogB L ∧ mvcc.hashAtLog L c h⌝))
    (mvcc.api.hashSamplePost Q rev) (mvcc.api.storedHash_readCb γ Q Hrb) hmiss)
    $$ [$Hpkg $Hok $Hst $Hs $Htk $HT $Hloan $Hau]
  iintro !> %h %cur %err ⟨Htk, HT, Herr, Hans⟩
  iapply HΦ
  iframe Htk HT Herr
  icases Hans with (⟨%L, %c, ⟨%σ, HQ, %hs⟩, -, %hr⟩ | Hmiss)
  · obtain ⟨hne, he, herr, hu⟩ := hr
    obtain ⟨rfl, rfl, hb, hk⟩ := hs
    iunfold mvcc.api.hashSamplePost
    iexists σ; iframe HQ
    ipureintro
    exact ⟨fun _ => herr, fun _ => mvcc.hashAnswerAt.stored hb hk hne he hu⟩
  · iexact Hmiss

theorem mvcc.hashStorage.HashByRev.wp_proof
    (hHBR : mvcc.store.hashByRev.spec (GF := GF) (hG := hG)) :
    mvcc.hashStorage.HashByRev.spec (GF := GF) (hG := hG) := by
  intro _ hp s γ rev T
  have hmiss :
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
          mvcc.isStore s γ ∗ mvcc.storeReaderC s γ ∗ True }}
        (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"hashByRev")) (Val #rev))
      {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
          mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err ∗ True }} := by
    iintro %Φ ⟨#Hpkg, #Hs, Hrd, -⟩ HΦ
    iapply (hHBR s γ rev) $$ [$Hpkg $Hs $Hrd]
    iintro !> %h %cur %err ⟨Hrd, Herr⟩
    iapply HΦ; iframe Hrd Herr
  have hit : ∀ h, iprop(True) ∗ mvcc.api.storedHash (GF := GF) γ.api h ⊢
      mvcc.readCbC γ (fun _ _ => iprop(True)) := by
    intro h
    iintro -
    iapply mvcc.readCbC_true
  iintro %Φ ⟨#Hpkg, #Hok, #Hst, #Hs, Htk, HT, #Hloan⟩ HΦ
  iapply (mvcc.hashStorage.HashByRev.wp_proofSample hp s γ rev T
    iprop(True) (fun _ _ _ => iprop(True)) (fun _ _ _ => iprop(True)) hit hmiss)
    $$ [$Hpkg $Hok $Hst $Hs $Htk $HT $Hloan]
  iintro !> %h %cur %err ⟨Htk, HT, Herr, -⟩
  iapply HΦ; iframe Htk HT Herr

end proof

end EtcdGrove
end Perennial
