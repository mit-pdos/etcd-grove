/- Lean-first (no Rocq counterpart).

The proof of `localVnode.notifySuccessor.spec`: the first successor (`firstSuccessor`), `Notify`
through the ring's `LocalTransport`, the reply trimmed to `NumSuccessors - 1` (7: `cfgOk`) and made
read-only; then under `vn.mu` (whose flag is `true`: `succ` was read non-nil, `Hw`) the merge, as
MIT Chord's: the reply's entries inserted in order (`insertSuccessor`, which keeps the ordered set
`succList`) up to the first nil, own or out-of-order one (the loop's `break`: a `wp_bind` of the loop
with its result as the postcondition), and the successors in the stretch it covered that it does not
list collected as suspects (`append`); after the lock, each suspect pinged and, if it does not
answer, removed under the lock again (`removeSuccessor`). Safety rests only on the insert and remove
specs keeping the lock invariant; the order checks (`between`, `bytes.Equal`) only choose what is
inserted or suspected.
-/
module

public import Proof.AbstractBullets
public import Chord.Spec.github_com.armon.go_chord.localVnode__notifySuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__firstSuccessor
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Notify
public import Chord.Proof.github_com.armon.go_chord.SuccShift
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Chord.Proof.github_com.armon.go_chord.SuccList
public import Chord.Spec.github_com.armon.go_chord.localVnode__insertSuccessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__removeSuccessor
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Ping
public import Chord.Spec.github_com.armon.go_chord.between
public import Perennial.Spec.bytes.Equal
public import Perennial.Spec.fmt.Errorf
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -8% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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
    (wp_firstSuccessor : localVnode.firstSuccessor.spec (GF := GF) (hG := hG))
    (wp_Notify : LocalTransport.Notify.spec (GF := GF) (hG := hG))
    (wp_Ping : LocalTransport.Ping.spec (GF := GF) (hG := hG))
    (wp_between : between.spec (GF := GF) (hG := hG))
    (wp_Equal : bytes.Equal.spec (GF := GF) (hG := hG))
    (wp_insertSuccessor : localVnode.insertSuccessor.spec (GF := GF) (hG := hG))
    (wp_removeSuccessor : localVnode.removeSuccessor.spec (GF := GF) (hG := hG)) :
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
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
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
  wp_apply (wp_firstSuccessor ok lv r γ) as %succ ⟨#Hsucc, #Hw⟩
  · iframe Hcore Hloc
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
  imod ownSlice_persist _ _ _ $$ Hcs with #Hcs
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  obtain ⟨Hlen8, hfl, hl0, hl1, hsh, hst⟩ := Hinvp
  -- `succ` was read non-nil, so the flag was `true` then (`Hw`), and it stays `true`
  icases Hw with (%Hn | #Hw)
  · exact absurd Hn Hif
  ihave %Hst := dghostVar_agree γ _ _ _ _ $$ Hw Hg2
  subst Hst
  (try wp_auto)
  ihave %Hcsl := ownSlice_len $$ Hcs
  ihave #Hvp' := Hvp
  iunfold vnodePtr at Hvp'
  icases Hvp' with ⟨%vv, %vid, -, #Hvvp, #Hvid, %Hvok⟩
  ihave #Hvvp2 := Hvvp
  iStructNamed Hvvp2
  irename Id => HvId
  irename Host => HvHost
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  -- the insert loop: each entry of the successor's list, up to the first nil, own or out of
  -- order one, inserted (`insertSuccessor` keeps `succList`)
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (j : Nat) (L : List Loc) (lastv sv : Loc),
      "vn" ∷ vn_ptr ↦ lv ∗ "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "s" ∷ s_ptr ↦ sv ∗ "last" ∷ last_ptr ↦ lastv ∗
      "covered" ∷ covered_ptr ↦ W64 (j : Int) ∗
      "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* L ∗
      "#HL" ∷ succList ok lv L ∗ "#Hlast" ∷ vnodePtr ok lastv ∗
      "%HLp" ∷ ⌜L.length = 8 ∧ j ≤ cs.length ∧ ∀ y ∈ cs.take j, y ≠ null⌝)))
    $$ [vn i s last covered Hsf Hss]
  · ihave HJ : (∃ (j : Nat) (L : List Loc) (lastv sv : Loc),
        "vn" ∷ vn_ptr ↦ lv ∗ "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "s" ∷ s_ptr ↦ sv ∗ "last" ∷ last_ptr ↦ lastv ∗
        "covered" ∷ covered_ptr ↦ W64 (j : Int) ∗
        "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* L ∗
        "#HL" ∷ succList ok lv L ∗ "#Hlast" ∷ vnodePtr ok lastv ∗
        "%HLp" ∷ ⌜L.length = 8 ∧ j ≤ cs.length ∧ ∀ y ∈ cs.take j, y ≠ null⌝ : IProp GF)
      $$ [vn i s last covered Hsf Hss]
    · iexists 0, succs, succ, _
      iframe vn i s last covered Hsf Hss Hsp Hsv
      ipureintro; exact ⟨Hlen8, by omega, by simp⟩
    wp_for HJ
    obtain ⟨HL8, hjc, hnn⟩ := HLp
    by_cases hj : j < cs.length
    · have hc : sint.Z (W64 (j : Int)) < sint.Z sl'.len := by
        have := Hcsl.1; have := Hcsl.2; word
      simp only [decide_eq_true hc, ↓reduceIte]
      (try wp_auto)
      have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
      obtain ⟨x, hx⟩ : ∃ x, cs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index sl' (sint.Z (W64 (j : Int))) cs DFrac.discard x h0) $$ [] as -
      · iframe Hcs; ipureintro; rw [hsj]; exact hx
      ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hx $$ Hcsp
      ihave #Hx' := Hx
      iunfold optVnodePtr at Hx'
      icases Hx' with (%Hxn | #Hxv)
      · subst Hxn
        (try wp_auto)
        wp_for_post
        isplitr
        · ipureintro; first | rfl | trivial
        iexists j, L, lastv, null
        iframe vn i s last covered Hsf Hss HL Hlast
        ipureintro; exact ⟨HL8, hjc, hnn⟩
      ihave #Hxv' := Hxv
      iunfold vnodePtr at Hxv'
      icases Hxv' with ⟨%xv, %xid, %Hxnn, #Hxp, #Hxid, %Hxok⟩
      ihave #Hxp2 := Hxp
      iStructNamed Hxp2
      irename Id => HxId
      irename Host => HxHost
      rw [decide_eq_false Hxnn]
      (try wp_auto)
      wp_apply (wp_Equal xv.Id' vv.Id' DFrac.discard DFrac.discard xid vid) $$ [] as -
      · iframe Hxid Hvid
      by_cases heq : xid = vid
      · rw [decide_eq_true heq]
        (try wp_auto)
        wp_for_post
        isplitr
        · ipureintro; first | rfl | trivial
        iexists j, L, lastv, x
        iframe vn i s last covered Hsf Hss HL Hlast
        ipureintro; exact ⟨HL8, hjc, hnn⟩
      rw [decide_eq_false heq]
      (try wp_auto)
      ihave #Hlast' := Hlast
      iunfold vnodePtr at Hlast'
      icases Hlast' with ⟨%lsv, %lid, -, #Hlsp, #Hlid, -⟩
      ihave #Hlsp2 := Hlsp
      iStructNamed Hlsp2
      irename Id => HlId
      irename Host => HlHost
      (try wp_auto)
      wp_apply (wp_between lsv.Id' vv.Id' xv.Id' DFrac.discard DFrac.discard DFrac.discard lid vid xid)
        $$ [] as -
      · iframe Hlid Hvid Hxid
      by_cases hb : ringBetween lid vid xid
      · rw [decide_eq_true hb]
        (try wp_auto)
        wp_apply (wp_insertSuccessor ok lv x succS L HL8) $$ [Hsf Hss]
          as ⟨%L', Hsf, Hss, #HL', %HL8'⟩
        · iframe Hsf Hss HL Hx
        (try wp_auto)
        wp_for_post
        iexists j + 1, L', x, x
        have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
        rw [hw]
        iframe vn i s last covered Hsf Hss HL' Hxv
        ipureintro
        refine ⟨HL8', by omega, ?_⟩
        intro y hy
        rw [List.take_add_one, List.getElem?_eq_getElem hj] at hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hnn y hy
        · simp only [Option.toList, List.mem_singleton] at hy
          rw [hy, (List.getElem_of_getElem? hx).2]; exact Hxnn
      · rw [decide_eq_false hb]
        (try wp_auto)
        wp_for_post
        isplitr
        · ipureintro; first | rfl | trivial
        iexists j, L, lastv, x
        iframe vn i s last covered Hsf Hss HL Hlast
        ipureintro; exact ⟨HL8, hjc, hnn⟩
    · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl'.len := by
        have := Hcsl.1; have := Hcsl.2; word
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      isplitr
      · ipureintro; first | rfl | trivial
      iexists j, L, lastv, sv
      iframe vn i s last covered Hsf Hss HL Hlast
      ipureintro; exact ⟨HL8, hjc, hnn⟩
  iintro %v ⟨%hv, %j, %L, %lastv, %sv, vn, i, s, last, covered, Hsf, Hss, #HL, #Hlast, %HLp⟩
  subst hv
  obtain ⟨HL8, hjc, hnn⟩ := HLp
  ihave #HLo := succList_opt ok lv L $$ HL
  ihave %Hssl := ownSlice_len $$ Hss
  ihave #Hsv' := Hsv
  iunfold vnodePtr at Hsv'
  icases Hsv' with ⟨%sucv, %sucid, -, #Hsucp, #Hsucid, -⟩
  ihave #Hsucp2 := Hsucp
  iStructNamed Hsucp2
  irename Id => HsId
  irename Host => HsHost
  ihave #Hlast' := Hlast
  iunfold vnodePtr at Hlast'
  icases Hlast' with ⟨%lsv, %lid, -, #Hlsp, #Hlid, -⟩
  ihave #Hlsp2 := Hlsp
  iStructNamed Hlsp2
  irename Id => HlId
  irename Host => HlHost
  (try wp_auto)
  have hsucc8 : sint.Z succS.len = 8 := by have := Hssl.1; have := Hssl.2; rw [HL8] at *; word
  -- the suspects loop: every successor in the stretch the successor's list covered but not in it
  ihave HK : (∃ (k : Nat) (ev : Loc) (ssl : GoSlice) (es : List Loc),
      "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "e" ∷ e_ptr ↦ ev ∗ "suspects" ∷ suspects_ptr ↦ ssl ∗
      "Hsus" ∷ ssl ↦* es ∗ "Hscap" ∷ ownSliceCap Loc ssl (DFrac.own 1) ∗
      "#Hes" ∷ ([∗list] e ∈ es, vnodePtr ok e) ∗ "Hss" ∷ succS ↦* L ∗ "%Hk" ∷ ⌜k ≤ 8⌝ : IProp GF)
    $$ [i e suspects Hss]
  · iexists 0, _, slice.nil, []
    iframe i e suspects Hss
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; omega
  wp_for HK
  by_cases hk : k < 8
  · have hc : sint.Z (W64 (k : Int)) < sint.Z succS.len := by rw [hsucc8]; word
    simp only [decide_eq_true hc, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨y, hy⟩ : ∃ y, L[k]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply (wp_load_slice_index succS (sint.Z (W64 (k : Int))) L (DFrac.own 1) y h0) $$ [Hss] as Hss
    · iframe Hss; ipureintro; rw [hsk]; exact hy
    ihave #Hy := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hy $$ HLo
    ihave #Hy' := Hy
    iunfold optVnodePtr at Hy'
    icases Hy' with (%Hyn | #Hyv)
    · subst Hyn
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + 1, null, ssl, es
      have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      rw [hw]
      iframe i e suspects Hsus Hscap Hes Hss
      ipureintro; omega
    ihave #Hyv' := Hyv
    iunfold vnodePtr at Hyv'
    icases Hyv' with ⟨%yv, %yid, %Hynn, #Hyp, #Hyid, -⟩
    ihave #Hyp2 := Hyp
    iStructNamed Hyp2
    irename Id => HyId
    irename Host => HyHost
    rw [decide_eq_false Hynn]
    (try wp_auto)
    wp_apply (wp_between sucv.Id' lsv.Id' yv.Id' DFrac.discard DFrac.discard DFrac.discard
      sucid lid yid) $$ [] as -
    · iframe Hsucid Hlid Hyid
    by_cases hb : ¬ ringBetween sucid lid yid
    · simp only [decide_eq_false hb, Bool.not_false]
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + 1, y, ssl, es
      have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      rw [hw]
      iframe i e suspects Hsus Hscap Hes Hss
      ipureintro; omega
    have hb' : ringBetween sucid lid yid := Decidable.of_not_not hb
    simp only [decide_eq_true hb', Bool.not_true]
    (try wp_auto)
    irename i => iK
    irename s => sIns
    ihave %Hwf := ownSlice_wf $$ Hcs
    have hjlen : sint.Z (W64 (j : Int)) = (j : Int) := by
      have := Hcsl.1; have := Hcsl.2; word
    have hjb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (j : Int)) ∧
        sint.Z (W64 (j : Int)) ≤ sint.Z sl'.cap := by
      refine ⟨by decide, by rw [hjlen]; word, ?_⟩
      have := Hcsl.1; have := Hcsl.2; have := Hwf.2; rw [hjlen]; word
    rw [ite_eq_left hjb]
    have hjb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (j : Int)) ∧
        sint.Z (W64 (j : Int)) ≤ sint.Z sl'.len := by
      refine ⟨by decide, by rw [hjlen]; word, ?_⟩
      have := Hcsl.1; have := Hcsl.2; rw [hjlen]; word
    ihave #Hcs2 := Hcs
    icases (ownSlice_slice (W64 0) (W64 (j : Int)) sl' DFrac.discard cs hjb2).1 $$ Hcs2
      with ⟨-, #Hmid, -⟩
    have hsub : subslice (sint.nat (W64 0)) (sint.nat (W64 (j : Int))) cs = cs.take j := by
      have : sint.nat (W64 (j : Int)) = j := by have := Hcsl.1; have := Hcsl.2; word
      unfold subslice
      rw [this, show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
    ihave #Hmid' : (slice.slice sl' Loc (W64 0) (W64 (j : Int)) ↦*□ cs.take j : IProp GF) $$ []
    · rw [← hsub]; iexact Hmid
    iclear Hmid
    irename Hmid' => Hmid
    ihave %Hmidl := ownSlice_len $$ Hmid
    (try wp_auto)
    -- the inner loop: is `y` listed in the covered prefix of the successor's list?
    wp_bind (App (App (App (Val doFor) _) _) _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (b : Bool) (m : Nat) (sv2 : Loc),
        "listed" ∷ listed_ptr ↦ b ∗ "i" ∷ i_ptr ↦ W64 (m : Int) ∗ "s" ∷ s_ptr ↦ sv2 ∗
        "e" ∷ e_ptr ↦ y)))
      $$ [listed i s e]
    · ihave HI : (∃ (m : Nat) (b : Bool) (sv2 : Loc),
          "listed" ∷ listed_ptr ↦ b ∗ "i" ∷ i_ptr ↦ W64 (m : Int) ∗ "s" ∷ s_ptr ↦ sv2 ∗
          "e" ∷ e_ptr ↦ y ∗ "%Hm" ∷ ⌜m ≤ j⌝ : IProp GF) $$ [listed i s e]
      · iexists 0, _, _
        iframe listed i s e
        ipureintro; omega
      wp_for HI
      have htl : (cs.take j).length = j := by simp; omega
      have hsl : sint.Z (slice.slice sl' Loc (W64 0) (W64 (j : Int))).len = (j : Int) := by
        have := Hmidl.1; have := Hmidl.2; rw [htl] at *; word
      have hjm : sint.Z (W64 (j : Int) - W64 0) = (j : Int) := by
        have := Hcsl.1; have := Hcsl.2; word
      by_cases hm : m < j
      · have hc : sint.Z (W64 (m : Int)) < sint.Z (slice.slice sl' Loc (W64 0) (W64 (j : Int))).len := by
          rw [hsl]; word
        have hc' : sint.Z (W64 (m : Int)) < sint.Z (W64 (j : Int) - W64 0) := by rw [hjm]; word
        simp only [decide_eq_true hc', ↓reduceIte]
        (try wp_auto)
        have h0 : 0 ≤ sint.Z (W64 (m : Int)) := by word
        (try simp only [h0, hc', _root_.and_self, ↓reduceIte])
        have hsm : (sint.Z (W64 (m : Int))).toNat = m := by word
        obtain ⟨z, hz⟩ : ∃ z, (cs.take j)[m]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        wp_apply (wp_load_slice_index _ (sint.Z (W64 (m : Int))) (cs.take j) DFrac.discard z h0) $$ [] as -
        · iframe Hmid; ipureintro; rw [hsm]; exact hz
        have hzm : z ∈ cs.take j := List.mem_of_getElem? hz
        have hznn : z ≠ null := hnn z hzm
        ihave #Hz := BigSepL.bigSepL_mem (Φ := fun p => optVnodePtr (GF := GF) ok p)
          (List.mem_of_mem_take hzm) $$ Hcsp
        iunfold optVnodePtr at Hz
        icases Hz with (%Hzn | #Hzv)
        · exact absurd Hzn hznn
        iunfold vnodePtr at Hzv
        icases Hzv with ⟨%zv, %zid, -, #Hzp, #Hzid, -⟩
        ihave #Hzp2 := Hzp
        iStructNamed Hzp2
        (try wp_auto)
        wp_apply (wp_Equal zv.Id' yv.Id' DFrac.discard DFrac.discard zid yid) $$ [] as -
        · iframe Hzid Hyid
        by_cases hq : zid = yid
        · rw [decide_eq_true hq]
          (try wp_auto)
          wp_for_post
          isplitr
          · ipureintro; first | rfl | trivial
          iexists true, m, z
          iframe listed i s e
        · rw [decide_eq_false hq]
          (try wp_auto)
          wp_for_post
          iexists m + 1, b, z
          have hw : W64 (m : Int) + W64 1 = W64 ((m + 1 : Nat) : Int) := by word
          rw [hw]
          iframe listed i s e
          ipureintro; omega
      · have hc : ¬ sint.Z (W64 (m : Int)) < sint.Z (W64 (j : Int) - W64 0) := by
          rw [hjm]; word
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        (try wp_auto)
        isplitr
        · ipureintro; first | rfl | trivial
        iexists b, m, sv2
        iframe listed i s e
    iintro %v ⟨%hv, %b, %m, %sv2, listed, i, s, e⟩
    subst hv
    (try wp_auto)
    have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
    cases b
    · -- not listed: a suspect
      simp only [Bool.not_false]
      (try wp_auto)
      wp_apply wp_slice_literal (V := Loc) [y]
      isplitr
      · ipureintro; rfl
      iintro %sly ⟨Hsly, -⟩
      wp_apply (wp_slice_append ssl es _ [y] (DFrac.own 1)) $$ [Hsus Hscap Hsly]
        as %ssl' ⟨Hsus, Hscap, -⟩
      · iframe Hsus Hscap Hsly
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + 1, y, ssl', es ++ [y]
      rw [hw]
      iframe iK e suspects Hsus Hscap Hss
      isplitl
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hes Hyv
      ipureintro; omega
    · simp only [Bool.not_true]
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + 1, y, ssl, es
      rw [hw]
      iframe iK e suspects Hsus Hscap Hes Hss
      ipureintro; omega
  · have hk8 : k = 8 := by omega
    subst hk8
    have hc : ¬ sint.Z (W64 ((8 : Nat) : Int)) < sint.Z succS.len := by rw [hsucc8]; decide
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    ihave %Hshape := succList_shape ok lv L $$ HL
    wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
    · iframe Hmu Hlk
      inext
      iunfold vnLockInv
      iexists succS, fingS, L, fings, lastf, pred, stab, tmr, true
      iframe
      isplitr
      · ipureintro
        exact ⟨HL8, hfl, hl0, hl1, Hshape, fun h => by cases h⟩
      iframe #
    (try wp_auto)
    -- the ping loop: a suspect that does not answer is removed (`removeSuccessor` keeps `succList`)
    ihave %Hsusl := ownSlice_len $$ Hsus
    ihave HP : (∃ (k : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hsus" ∷ ssl ↦* es ∗ "Htok" ∷ threadTok ∗ "%Hk" ∷ ⌜k ≤ es.length⌝ : IProp GF)
      $$ [i e Hsus Htok]
    · iexists 0, _
      iframe i e Hsus Htok
      ipureintro; omega
    wp_for HP
    by_cases hk : k < es.length
    · have hc : sint.Z (W64 (k : Int)) < sint.Z ssl.len := by
        have := Hsusl.1; have := Hsusl.2; word
      simp only [decide_eq_true hc, ↓reduceIte]
      (try wp_auto)
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨z, hz⟩ : ∃ z, es[k]? = some z := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index ssl (sint.Z (W64 (k : Int))) es (DFrac.own 1) z h0) $$ [Hsus] as Hsus
      · iframe Hsus; ipureintro; rw [hsk]; exact hz
      ihave #Hzv := BigSepL.bigSepL_lookup (Φ := fun _ p => vnodePtr (GF := GF) ok p) hz $$ Hes
      (try wp_auto)
      wp_apply (wp_Ping ok r lt t z) $$ [Htok] as %alive %perr ⟨Htok, -⟩
      · iframe Hlt Hzv
        iexact Htok
      (try wp_auto)
      have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      cases alive
      · simp only [Bool.not_false]
        (try wp_auto)
        wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
        iunfold vnLockInv at Hinv
        icases Hinv with ⟨%succS2, %fingS2, %succs2, %fings2, %lastf2, %pred2, %stab2, %tmr2, %started2,
          Hsf2, Hss2, Hff2, Hfs2, Hlf2, Hpr2, Hst2, Htm2, Hg3, %Hinvp2, #Hsp2, #Hfp2, #Hpp2⟩
        obtain ⟨Hlen82, hfl2, hl02, hl12, -, -⟩ := Hinvp2
        ihave %Hst2' := dghostVar_agree γ _ _ _ _ $$ Hw Hg3
        subst Hst2'
        (try wp_auto)
        wp_apply (wp_removeSuccessor ok lv z succS2 succs2 Hlen82) $$ [Hsf2 Hss2]
          as ⟨%L2, Hsf2, Hss2, #HL2, %HL28⟩
        · iframe Hsf2 Hss2 Hsp2 Hzv
        (try wp_auto)
        ihave %Hshape2 := succList_shape ok lv L2 $$ HL2
        wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ)
          $$ [Hlk Hsf2 Hss2 Hff2 Hfs2 Hlf2 Hpr2 Hst2 Htm2 Hg3]
        · iframe Hmu Hlk
          inext
          iunfold vnLockInv
          iexists succS2, fingS2, L2, fings2, lastf2, pred2, stab2, tmr2, true
          iframe
          isplitr
          · ipureintro
            exact ⟨HL28, hfl2, hl02, hl12, Hshape2, fun h => by cases h⟩
          iframe #
        (try wp_auto)
        wp_for_post
        iframe
        iexists k + 1, z
        rw [hw]
        iframe i e Hsus Htok
        ipureintro; omega
      · simp only [Bool.not_true]
        (try wp_auto)
        wp_for_post
        iframe
        iexists k + 1, z
        rw [hw]
        iframe i e Hsus Htok
        ipureintro; omega
    · have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z ssl.len := by
        have := Hsusl.1; have := Hsusl.2; word
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iapply errOk_nil

end proof

end github_com.armon.go_chord

end Perennial
