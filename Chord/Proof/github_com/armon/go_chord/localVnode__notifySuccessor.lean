/- Lean-first (no Rocq counterpart).

The proof of `localVnode.notifySuccessor.spec`: the first successor (`firstSuccessor`), `Notify`
through the ring's `LocalTransport`, the reply trimmed to `NumSuccessors - 1` (7: `cfgOk`), then
under `vn.mu` each non-nil entry not this vnode (by `Vnode.String`) written at `idx + 1`
(`shapeAt_set` keeps `succShape`). One case left open: the flag `started` false at the second
critical section (`vnLockInv`'s flag is not monotone; see the `sorry`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__notifySuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__firstSuccessor
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Notify
public import Chord.Proof.github_com.armon.go_chord.SuccShift
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.fmt.Errorf
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem localVnode.notifySuccessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG))
    (wp_firstSuccessor : localVnode.firstSuccessor.spec (GF := GF) (hG := hG))
    (wp_Notify : LocalTransport.Notify.spec (GF := GF) (hG := hG)) :
    localVnode.notifySuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv
  wp_start as ⟨#Hcore, Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ ∃ lt t : Loc,
      isRingSharedAt ok r lt t : IProp GF) $$ []
  · unfold isVnodeCore vnLocal isRingShared; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, %lt, %t, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      sync.isMutex (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  ihave #Hsh' := Hsh
  iunfold isRingSharedAt at Hsh'
  icases Hsh' with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, #Htr, #Hrmu, #Hlt⟩
  ihave #Hlt' := Hlt
  iunfold isLocalTr at Hlt'
  icases Hlt' with ⟨%lm, -, -, #Hout, -⟩
  ihave %Hsmall : ⌜okSmall ok⌝ $$ [Hout]
  · unfold isTCPOut
    icases Hout with ⟨%sock, %tmo, %mi, -, -, -, -, -, -, %h⟩
    ipureintro; exact h
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  wp_apply (wp_firstSuccessor ok lv) as %succ #Hsucc
  · iframe Hcore
  (try wp_auto)
  wp_if_destruct
  · -- no successor: an error
    wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e ⟨-, %es, -, He⟩
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    (try wp_auto)
    iapply HΦ
    ihave Hok := errorfErr_errOk _ _ _ _ $$ He
    iframe Hok Htok
  iunfold optVnodePtr at Hsucc
  icases Hsucc with (%Hn | #Hsv)
  · exact absurd Hn Hif
  wp_apply (wp_Notify ok r lt t succ (lv.[localVnode, go!"Vnode"])) $$ [Htok]
    as %sl %err ⟨Htok, #Herr, Hres⟩
  · iframe Hsh Hsv Hvp
    iexact Htok
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    iapply HΦ
    iframe Htok Herr
  | nil =>
  icases Hres with (%Hne | ⟨-, %ps, Hsl, #Hps⟩)
  · exact absurd rfl Hne
  iStructNamed Hcv
  obtain ⟨⟨-, Hns, -, -⟩, -⟩ := Hcok
  ihave #Hnull : optVnodePtr (GF := GF) ok null $$ []
  · iunfold optVnodePtr; ileft; ipureintro; rfl
  (try wp_auto)
  rw [Hns]
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (sl' : GoSlice) (cs : List Loc),
      succ_list_ptr ↦ sl' ∗ sl' ↦* cs ∗ ⌜cs.length ≤ 7⌝ ∗ [∗list] p ∈ cs, optVnodePtr ok p)))
    $$ [succ_list max_succ Hsl]
  · wp_if_destruct
    · ihave %Hwf := ownSlice_wf $$ Hsl
      have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 8 - W64 1) ∧
          sint.Z (W64 8 - W64 1) ≤ sint.Z sl.cap := by
        refine ⟨by word, by word, ?_⟩
        have := Hwf.2; word
      rw [ite_eq_left hb]
      (try wp_auto)
      have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 8 - W64 1) ∧
          sint.Z (W64 8 - W64 1) ≤ sint.Z sl.len := ⟨by word, by word, by word⟩
      icases (ownSlice_slice (W64 0) (W64 8 - W64 1) sl _ ps hb2).1 $$ Hsl with ⟨-, Hmid, -⟩
      ihave #Hmidp := optPtrs_of_mem (GF := GF) ok ps
        (subslice (sint.nat (W64 0)) (sint.nat (W64 8 - W64 1)) ps) null
        (by
          intro x hx
          exact Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hx))) $$ Hps Hnull
      iframe
      iframe Hmidp
      ipureintro
      have : sint.nat (W64 8 - W64 1) = 7 := by word
      simp only [subslice, List.length_drop, List.length_take, this]
      exact ⟨trivial, Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_left _ _)⟩
    · (try wp_auto)
      iframe
      isplitr
      · ipureintro
        have := Hlen.1; have := Hlen.2; word
      iexact Hps
  iintro %v ⟨%hv, %sl', %cs, succ_list, Hcs, %Hcsl, #Hcsp⟩
  subst hv
  (try wp_auto)
  wp_apply wp_Lock _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  obtain ⟨Hlen8, hfl, hl0, hl1, hsh, hst⟩ := Hinvp
  cases started
  · -- BLOCKED (sorry `notifySuccessor_started_false`): `started` is false here, so every successor
    -- is nil and the writes below (`successors[idx+1] = s`, `s` non-nil) break `vnLockInv`'s clause
    -- `started = false → every successor nil`. In Go this cannot happen (`succ` was read non-nil
    -- under `vn.mu` and nothing resets the flag), but `vnLockInv` does not make the flag monotone:
    -- the creator's half of `ghostVar γ` could, as far as the invariant says, set it back to
    -- false between the two critical sections. Fix (Api.lean's slot body): a monotone flag, e.g.
    -- once true the invariant holds a persistent witness (`ghostVar` discarded at `true`).
    sorry
  (try wp_auto)
  ihave HJ : (∃ (j : Nat) (L : List Loc) (sv : Loc) (iv : w64), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "s" ∷ s_ptr ↦ sv ∗ "idx" ∷ idx_ptr ↦ iv ∗ "Hss" ∷ succS ↦* L ∗ "Hcs" ∷ sl' ↦* cs ∗
      "#HL" ∷ ([∗list] p ∈ L, optVnodePtr ok p) ∗
      "%HLp" ∷ ⌜L.length = 8 ∧ shapeAt (j + 1) L ∧ j ≤ cs.length⌝ : IProp GF)
    $$ [i s idx Hss Hcs]
  · iexists 0, succs, _, _
    iframe
    isplitr
    · iexact Hsp
    ipureintro
    refine ⟨Hlen8, shapeAt_one succs (by intro h; simp [h] at Hlen8) hsh, by omega⟩
  wp_for HJ
  ihave %Hcsl := ownSlice_len $$ Hcs
  by_cases hj : j < cs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl'.len := by have := Hcsl.1; have := Hcsl.2; word
    simp only [decide_eq_true hc, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, cs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index sl' (sint.Z (W64 (j : Int))) cs (DFrac.own 1) x h0) $$ [Hcs] as Hcs
    · iframe Hcs; ipureintro; rw [hsj]; exact hx
    ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hx $$ Hcsp
    ihave #Hx' := Hx
    iunfold optVnodePtr at Hx'
    icases Hx' with (%Hxn | #Hxv)
    · subst Hxn
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply wp_Unlock _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
      · iframe Hmu Hlk
        inext
        iunfold vnLockInv
        iexists succS, fingS, L, fings, lastf, pred, stab, tmr, true
        iframe
        isplitr
        · ipureintro
          exact ⟨HLp.1, hfl, hl0, hl1, shapeAt_succShape _ _ HLp.2.1, fun h => by cases h⟩
        iframe #
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil
    ihave #Hxv' := Hxv
    iunfold vnodePtr at Hxv'
    icases Hxv' with ⟨%xv, %xid, %Hxnn, #Hxp, #Hxid, %Hxok⟩
    ihave #Hvp' := Hvp
    iunfold vnodePtr at Hvp'
    icases Hvp' with ⟨%vv, %vid, -, #Hvvp, #Hvid, %Hvok⟩
    rw [decide_eq_false Hxnn]
    (try wp_auto)
    wp_apply (wp_String x xv xid (by have := (Hsmall _ Hxok).1; simp only at this; omega)) as %sx -
    · iframe Hxp Hxid
    ihave #HsV : iprop({{ True }}
        (App (Val #(methods (go.GoType.PointerType localVnode.ty) go!"String" #lv)) (Val #()))
        {{ (s : GoString), RET #s; True }}) $$ []
    · iintro !> %Φ' - HΦ'
      wp_method_call
      (try wp_auto)
      wp_apply (wp_String (lv.[localVnode, go!"Vnode"]) vv vid
        (by have := (Hsmall _ Hvok).1; simp only at this; omega)) as %sv' -
      · iframe Hvvp Hvid
      iapply HΦ'
      itrivial
    wp_apply HsV as %sv' -
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply wp_Unlock _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
      · iframe Hmu Hlk
        inext
        iunfold vnLockInv
        iexists succS, fingS, L, fings, lastf, pred, stab, tmr, true
        iframe
        isplitr
        · ipureintro
          exact ⟨HLp.1, hfl, hl0, hl1, shapeAt_succShape _ _ HLp.2.1, fun h => by cases h⟩
        iframe #
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil
    (try wp_auto)
    ihave %Hssl := ownSlice_len $$ Hss
    have hj7 : j + 1 < 8 := by have := Hcsl.1; have := Hcsl.2; omega
    have hb : 0 ≤ sint.Z (W64 (j : Int) + W64 1) ∧ sint.Z (W64 (j : Int) + W64 1) < sint.Z succS.len := by
      have := Hssl.1; have := Hssl.2; constructor <;> word
    rw [ite_eq_left hb]
    wp_apply (wp_store_slice_index succS (sint.Z (W64 (j : Int) + W64 1)) L x) $$ [Hss] as Hss
    · iframe Hss; ipureintro; constructor <;> word
    have hjn : (sint.Z (W64 (j : Int) + W64 1)).toNat = j + 1 := by word
    rw [hjn]
    ihave #HL' := optPtrs_of_mem (GF := GF) ok L (L.set (j + 1) x) x
      (by
        intro y hy
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact Or.inl hy
        · exact Or.inr (Or.inr rfl)) $$ HL Hx
    wp_for_post
    iframe
    iexists j + 1, L.set (j + 1) x, x, W64 (j : Int)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    iframe
    isplitr
    · iexact HL'
    ipureintro
    refine ⟨by simp [HLp.1], shapeAt_set (j + 1) L x (by omega) Hxnn (by rw [HLp.1]; omega) HLp.2.1, hj⟩
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl'.len := by
      have := Hcsl.1; have := Hcsl.2; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_Unlock _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
    · iframe Hmu Hlk
      inext
      iunfold vnLockInv
      iexists succS, fingS, L, fings, lastf, pred, stab, tmr, true
      iframe
      isplitr
      · ipureintro
        exact ⟨HLp.1, hfl, hl0, hl1, shapeAt_succShape _ _ HLp.2.1, fun h => by cases h⟩
      iframe #
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iapply errOk_nil

end proof

end github_com.armon.go_chord

end Perennial
