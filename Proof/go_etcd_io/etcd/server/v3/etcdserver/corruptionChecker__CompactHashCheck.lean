/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/corruptionChecker__CompactHashCheck.lean` (#99,
2026-12-19). Lean-first (no Rocq counterpart): over `uncheckedRevisions`' spec (hash answers of positive
revisions) and `checkPeerHashes`' (no alarm); the contract has no `TriggerCorruptAlarm`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__CompactHashCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__checkPeerHashes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__uncheckedRevisions
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Duration
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  CorruptionCheck

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A read-only range loop whose body may `continue` or `return`** (`getRemotePeerURLs.lean`'s
`continue` loop with `CheckDuplicateURL.lean`'s `return`). -/
private theorem wp_slice_for_range_rcr {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, (⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs) ∨
            (∃ v, ⌜bv = returnVal v⌝ ∗ Φ bv) }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  try wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv (⟨%hbv, HP, Hs⟩ | ⟨%v, %hbv, HΦr⟩)
    rotate_left
    · subst hbv
      iapply wp_for_post_return
      (try wp_auto)
      iexact HΦr
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    rcases hbv with hbv | hbv <;> subst hbv
    · iapply wp_for_post_do
      try wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
    · iapply wp_for_post_continue
      try wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem corruptionChecker.CompactHashCheck.wp_proof
    (hUnchecked : corruptionChecker.uncheckedRevisions.spec (GF := GF) (hG := hG))
    (hCheck : corruptionChecker.checkPeerHashes.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZDur : zap.Duration.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG)) :
    corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) := by
  intro V cm hz
  wp_start
  icases Hpre with ⟨#Hck, #Hhash, #Hpeer, Hrd, Htok⟩
  ihave #Hck' := Hck
  iunfold CorruptionCheck.checkerOk at Hck'
  icases Hck' with ⟨%lg, #Hlg, #Hlgok, #Hhz, #Hguard⟩
  ihave #Hhash' := Hhash
  iunfold CorruptionCheck.hasherHashOk at Hhash'
  icases Hhash' with ⟨#Hagree, %ty, %v, %Hhzeq, #HMid, #HRT, #HHBR, #HHs⟩
  ihave #Hpeer' := Hpeer
  iunfold CorruptionCheck.hasherPeerOk at Hpeer'
  icases Hpeer' with ⟨%ty', %v', %Hhzeq', #HPH⟩
  subst Hhzeq
  obtain ⟨rfl, rfl⟩ := (interface_mkOk_inj _ _ _ _).1 Hhzeq'
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply HMid as %mid
  wp_apply hIDString mid as %s0 -
  wp_apply hZString as %f1 -
  wp_apply HRT as %d
  wp_apply hZDur as %f2 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo lg _ _ $$ []
  · iframe #
  (try wp_auto)
  wp_apply hUnchecked V cm (interface.mkOk ty v) $$ [Hrd Htok] as %hsl ⟨Hrd, Htok, %hs, Hhs, #HhsH, %Hpos⟩
  · iframe #; iframe Hrd Htok
  (try wp_auto)
  wp_apply (wp_slice_for_range_rcr _ hsl hs (DFrac.own 1) _ (fun _ => iprop(
      ∃ (h0 : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (k : w64),
        hash_ptr ↦ h0 ∗ i_ptr ↦ k ∗ cm_ptr ↦ cm ∗ hashes_ptr ↦ hsl ∗ checkerReader cm ∗ V.Tok ∗
        (checkerReader cm ∗ V.Tok -∗ Φ #()))))
    $$ Hhs [hash i cm hashes Hrd Htok HΦ]
  · iexists _, _; iframe
  · imodintro
    iintro %j %x %hx ⟨%h0, %k, hash, i, cm, hashes, Hrd, Htok, HΦ⟩ Hhs
    ihave #HxH := BigSepL.bigSepL_lookup
      (Φ := fun _ (h : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) =>
        iprop(□ V.H h.Revision' h.CompactRevision' h.Hash')) hx $$ HhsH
    have hxpos := Hpos x (List.mem_of_getElem? hx)
    ihave #HPHx := HPH $$ %x.Revision' %hxpos
    (try wp_auto)
    wp_apply HPHx $$ Htok as %psl ⟨Htok, %ps, Hps, #HpsA⟩
    (try wp_auto)
    by_cases hl : (psl : GoSlice).len = W64 0
    · -- no peer: `continue`
      rw [decide_eq_true hl]
      (try wp_auto)
      ileft
      iframe Hhs
      isplitr
      · ipureintro; simp
      iexists x, (W64 (j : Int)); iframe
    · rw [decide_eq_false hl]
      (try wp_auto)
      wp_apply hCheck V cm (interface.mkOk ty v) x psl ps $$ [Hps] as %b Hps
      · iframe #; iframe Hps
      wp_if_destruct
      · -- skipped some members: the next hash
        (try wp_auto)
        ileft
        iframe Hhs
        isplitr
        · ipureintro; simp
        iexists x, (W64 (j : Int)); iframe
      · -- checked on the whole cluster: `return`
        (try wp_auto)
        wp_apply hZInt as %f3 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f3]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hInfo lg _ _ $$ []
        · iframe #
        (try wp_auto)
        iright
        iexists _
        isplitr
        · ipureintro; rfl
        (try wp_auto)
        iapply HΦ; iframe
  iintro ⟨%h0, %k, hash, i, cm, hashes, Hrd, Htok, HΦ⟩ Hhs
  (try wp_auto)
  wp_apply hZInt as %f3 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f3]
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo lg _ _ $$ []
  · iframe #
  (try wp_auto)
  iapply HΦ; iframe

end proof

end EtcdGrove
end Perennial
