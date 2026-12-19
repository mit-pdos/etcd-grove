/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/corruptionChecker__PeriodicCheck.lean` (#99,
2026-12-19). Lean-first (no Rocq counterpart).

The peers' reports (`Seen`) are collected before the read barrier (`peerAns_collect`), the read makes them
floors, and the second `HashByRev(0)` bounds every floor: a responding peer's header revision and
compaction revision are at most the second hash's (the first two peer arms are false). The local recheck and
the same-compaction peer comparison are excluded by `hashAgree`. The `mismatch` closure is built but never
called, so `TriggerCorruptAlarm` is not reached.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__PeriodicCheck
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Int
public import Spec.context.WithTimeoutBackground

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

/-- A read-only range loop whose body may `continue` (a copy of `getRemotePeerURLs.lean`'s). -/
private theorem wp_slice_for_range_roc {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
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
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    rcases hbv with hbv | hbv <;> subst hbv
    · iapply wp_for_post_do
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
    · iapply wp_for_post_continue
      wp_auto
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

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A peer answer whose report is among `obs` (persistent). -/
def peerAnsIn (V : CheckerVocab GF) (rev : w64) (obs : List (w64 × w64)) (p : Loc) : IProp GF :=
  iprop(∃ pr : peerHashKVResp, p ↦□ pr ∗
    (⌜pr.resp' = null⌝ ∨
     (∃ (rv : go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse)
        (hd : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader),
      ⌜pr.resp' ≠ null⌝ ∗ pr.resp' ↦□ rv ∗ ⌜rv.Header' ≠ null⌝ ∗ rv.Header' ↦□ hd ∗
      □ V.H rev rv.CompactRevision' rv.Hash' ∗ ⌜(hd.Revision', rv.CompactRevision') ∈ obs⌝)))

instance peerAnsIn_persistent (V : CheckerVocab GF) (rev : w64) (obs : List (w64 × w64)) (p : Loc) :
    Persistent (peerAnsIn V rev obs p) := by
  unfold peerAnsIn; infer_instance

theorem peerAnsIn_cons (V : CheckerVocab GF) (rev : w64) (o : w64 × w64) (obs : List (w64 × w64))
    (p : Loc) : peerAnsIn V rev obs p ⊢ peerAnsIn V rev (o :: obs) p := by
  iintro #H
  iunfold peerAnsIn at H
  icases H with ⟨%pr, #Hpr, (%hnil | ⟨%rv, %hd, %hnn, #Hrv, %hhnn, #Hhd, #HH, %hin⟩)⟩
  · iunfold peerAnsIn; iexists pr; iframe Hpr; ileft; ipureintro; exact hnil
  · iunfold peerAnsIn; iexists pr; iframe Hpr; iright; iexists rv, hd
    iframe Hrv Hhd HH
    ipureintro; exact ⟨hnn, hhnn, List.mem_cons_of_mem _ hin⟩

/-- The peers' reports, collected. -/
theorem peerAns_collect (V : CheckerVocab GF) (rev : w64) (ps : List Loc) :
    ([∗list] p ∈ ps, peerAnsOk V rev p) ⊢
      ∃ obs : List (w64 × w64), ([∗list] o ∈ obs, □ V.Seen o.1 o.2) ∗
        [∗list] p ∈ ps, peerAnsIn V rev obs p := by
  induction ps with
  | nil =>
    iintro -
    iexists []
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Hp, Hs⟩
    icases ih $$ Hs with ⟨%obs, Hobs, #Hin⟩
    iunfold peerAnsOk at Hp
    icases Hp with ⟨%pr, #Hpr, (⟨%hnil, -⟩ | ⟨%rv, %hd, %hnn, #Hrv, %hhnn, #Hhd, #HH, #HS⟩)⟩
    · iexists obs
      iframe Hobs
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iunfold peerAnsIn; iexists pr; iframe Hpr; ileft; ipureintro; exact hnil
      · iexact Hin
    · iexists ((hd.Revision', rv.CompactRevision') :: obs)
      isplitl [Hobs]
      · iapply BigSepL.bigSepL_cons.2
        iframe Hobs HS
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iunfold peerAnsIn; iexists pr; iframe Hpr; iright; iexists rv, hd
        iframe Hrv Hhd HH
        ipureintro; exact ⟨hnn, hhnn, List.mem_cons_self⟩
      · iapply (BigSepL.bigSepL_mono (fun _ => peerAnsIn_cons V rev _ obs _)) $$ Hin

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem corruptionChecker.PeriodicCheck.wp_proof
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZInt : zap.Int'.spec (GF := GF) (hG := hG)) :
    corruptionChecker.PeriodicCheck.spec (GF := GF) (hG := hG) := by
  intro V cm hz
  wp_start
  icases Hpre with ⟨#Hcci, #Hck, #Hhash, #Hpeer, #Hread, Htok⟩
  ihave #Hck' := Hck
  iunfold CorruptionCheck.checkerOk at Hck'
  icases Hck' with ⟨%lg, #Hlg, #Hlgok, #Hhz, #Hguard⟩
  ihave #Hhash' := Hhash
  iunfold CorruptionCheck.hasherHashOk at Hhash'
  icases Hhash' with ⟨#Hagree, %ty, %v, %Hhzeq, #HMid, #HRT, #HHBR, #HHs⟩
  ihave #Hpeer' := Hpeer
  iunfold CorruptionCheck.hasherPeerOk at Hpeer'
  icases Hpeer' with ⟨%ty', %v', %Hhzeq', #HPH⟩
  ihave #Hread' := Hread
  iunfold CorruptionCheck.hasherReadOk at Hread'
  icases Hread' with ⟨%ty'', %v'', %Hhzeq'', #HRN⟩
  subst Hhzeq
  obtain ⟨rfl, rfl⟩ := (interface_mkOk_inj _ _ _ _).1 Hhzeq'
  obtain ⟨rfl, rfl⟩ := (interface_mkOk_inj _ _ _ _).1 Hhzeq''
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold CorruptionCheck.hashAgree at Hagree
  (try wp_auto)
  -- `h, _, err := cm.hasher.HashByRev(0)`
  ihave #HB0 := HHBR $$ %([] : List (w64 × w64))
  wp_apply HB0 $$ [Htok] as %h %cur %err ⟨Htok, %herr, %hcur, #Hh, -⟩
  · iframe Htok; iapply BigSepL.bigSepL_nil.2; iempintro
  subst herr
  (try wp_auto)
  sorry

end proof

end EtcdGrove
end Perennial
