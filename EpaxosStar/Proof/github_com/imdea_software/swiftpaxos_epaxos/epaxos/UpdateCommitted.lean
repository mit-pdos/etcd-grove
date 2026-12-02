/-
`(*Replica).updateCommitted` (the part `EpaxosStar/`'s own). EPaxos*'s model has no
`CommittedUpTo` (it is the executor's, plan §12.13): the spec says only that the scan keeps
`ownRep`'s `CommittedUpTo` conjunct (`repCut`: some `cut` with `cutBounds`, so that
`CommittedUpTo[q] + 1` indexes the row), and the rows unchanged. It holds over any slot predicate
from which an instance can be read (`SlotReadable`), only below the row's last slot (which
`instBounds` gives the representation, `instAtP_slot`), so a caller can keep a slot's pointer known
across the call.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.InstsP

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model epaxosProof

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `cutBounds` after `CommittedUpTo[q] = c + 1`, the slot `c + 1` being below the row's last. -/
theorem cutBounds_step (ws : List w32) (k : Nat) (c : w32) (hk : ws[k]? = some c)
    (hcb : cutBounds (ws.map sint.Z)) (hb : (sint.Z (c + W32 1)).toNat + 2 ≤ MAX_INSTANCE) :
    cutBounds ((ws.set k (c + W32 1)).map sint.Z) := by
  have hc := hcb.2 _ (List.mem_map.mpr ⟨c, List.mem_of_getElem? hk, rfl⟩)
  have hc1 : sint.Z (c + W32 1) = sint.Z c + 1 := by
    have := hc.2; unfold MAX_INSTANCE at *; word
  refine ⟨by rw [List.length_map, List.length_set]; simpa using hcb.1, fun d hd => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
  rcases List.mem_or_eq_of_mem_set hw with hw | rfl
  · exact hcb.2 _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  · omega

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

/-- `ownRep`'s `CommittedUpTo` conjunct. -/
abbrev repCut (r : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (cut : List Int), efld r go!"CommittedUpTo" ↦□ sl ∗
    ownI32s sl (DFrac.own 1) cut ∗ ⌜cutBounds cut⌝)

/-- **`updateCommitted(q)`** (under the framework's lock `r.M`): the rows unchanged, `CommittedUpTo`
some cut within bounds. -/
theorem wp_updateCommittedP (γ : EpNames) (i : Nat) (r rr : Loc) (L : List GoString) (p : FwPtrs)
    (Rext : IProp GF) (q : w32) (hq : 0 ≤ sint.Z q ∧ sint.Z q < nR)
    (P : InstId → Loc → IProp GF) (hP : SlotReadable P) :
    {{ pkgInit_epaxos (GF := GF) ∗ efld r go!"Replica" ↦□ rr ∗ isReplicaFw γ rr i L p Rext ∗
        repInstsP r P ∗ repCut r }}
      (App (Val (r @!! go.GoType.PointerType epaxos.Replica.ty @!! go!"updateCommitted"))
        (Val #q))
    {{ RET #(); repInstsP r P ∗ repCut r }} := by
  wp_start as ⟨#Hrr, #Hfw, Hins, Hcut⟩
  ihave #Hlock := isReplicaFw_lock _ _ _ _ _ _ $$ Hfw
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, HR⟩
  have hq' : (sint.Z q).toNat < nR := by omega
  have eq : sint.Z (W64 (sint.Z q)) = sint.Z q := by word
  icases Hcut with ⟨%cut, %cv, #Hcutf, Hcuto, %Hcb⟩
  unfold ownI32s
  icases Hcuto with ⟨%ws0, Hcutsl, %Hws0⟩
  ihave HI : (∃ ws : List w32,
      "Hcutsl" ∷ cut ↦* ws ∗ "%Hc" ∷ ⌜cutBounds (ws.map sint.Z)⌝ : IProp GF) $$ [Hcutsl]
  · iexists ws0; iframe Hcutsl; ipureintro; rw [Hws0]; exact Hcb
  wp_for HI
  ihave %Hcutlen := ownSlice_len _ _ _ $$ Hcutsl
  have hwl : ws.length = nR := by have := Hc.1; simpa using this
  obtain ⟨c, hcw⟩ : ∃ c, ws[(sint.Z q).toNat]? = some c :=
    ⟨ws[(sint.Z q).toNat]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hcb : -1 ≤ sint.Z c ∧ sint.Z c + 2 ≤ MAX_INSTANCE :=
    Hc.2 _ (List.mem_map.mpr ⟨c, List.mem_of_getElem? hcw, rfl⟩)
  have hc1 : sint.Z (c + W32 1) = sint.Z c + 1 := by
    have := hcb.2; unfold MAX_INSTANCE at *; word
  have hn1 : (sint.Z (c + W32 1)).toNat < MAX_INSTANCE := by
    have := hcb.2; omega
  icases repInstsP_acc r P ⟨(sint.Z q).toNat, (sint.Z (c + W32 1)).toNat⟩ hq' hn1 $$ Hins with
    ⟨%iss, %rows, %row, %ptrs, %ptr, #Hiss, #Hrows, %Hrow, Hptrs, %Hptr, Hx, Hclose⟩
  ihave %Hrlen := ownSlice_len _ _ _ $$ Hrows
  ihave %Hplen := ownSlice_len _ _ _ $$ Hptrs
  wp_auto
  have h1 : 0 ≤ sint.Z (W64 (sint.Z q)) ∧ sint.Z (W64 (sint.Z q)) < sint.Z iss.len := by
    have := hq.1; have hl := (List.getElem?_eq_some_iff.mp Hrow).1
    have := Hrlen.1; constructor <;> word
  have h3 : 0 ≤ sint.Z (W64 (sint.Z q)) ∧ sint.Z (W64 (sint.Z q)) < sint.Z cut.len := by
    have := hq.1; have := hq.2; have := Hcutlen.1
    ep_n; unfold nR at *; constructor <;> word
  simp only [h1, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index iss _ rows _ row h1.1 $$ [$Hrows] as -
  · ipureintro; rw [eq]; exact Hrow
  simp only [h3, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index cut _ _ _ c h3.1 $$ [$Hcutsl] as Hcutsl
  · ipureintro; rw [eq]; exact hcw
  have eq2 : sint.Z (W64 (sint.Z (c + W32 1))) = sint.Z (c + W32 1) := by word
  have h2 : 0 ≤ sint.Z (W64 (sint.Z (c + W32 1))) ∧
      sint.Z (W64 (sint.Z (c + W32 1))) < sint.Z row.len := by
    have := Hptr.2; have := Hplen.1; have := hcb.1; have := hcb.2
    unfold MAX_INSTANCE at *; constructor <;> word
  simp only [h2, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index row _ ptrs _ ptr h2.1 $$ [$Hptrs] as Hptrs
  · ipureintro; rw [eq2]; exact Hptr.1
  have hpset : ptrs.set (sint.Z (c + W32 1)).toNat ptr = ptrs := by
    have := List.getElem?_eq_some_iff.mp Hptr.1
    rw [← this.2]; exact List.set_getElem_self this.1
  icases hP _ _ $$ Hx with (⟨%Hnull, Hx⟩ | ⟨%Hb, %y, Hy, Hback⟩)
  · -- no instance: the scan stops
    subst Hnull
    wp_auto
    wp_if_destruct
    all_goals try (exact absurd Hif false_neq_true)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked $HR]
    ihave Hins := Hclose $$ %null %(P ⟨(sint.Z q).toNat, (sint.Z (c + W32 1)).toNat⟩) [Hptrs] Hx
    · rw [hpset]; iexact Hptrs
    rw [updP_self]
    iapply HΦ
    iframe Hins
    iexists cut, ws.map sint.Z; iframe Hcutf
    isplitl [Hcutsl]
    · unfold ownI32s; iexists ws; iframe Hcutsl; ipureintro; rfl
    · ipureintro; exact Hc
  · -- an instance: test its status
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hy
    rw [show decide (ptr = null) = false from decide_eq_false Hnn]
    simp only [Bool.not_false]
    wp_auto
    simp only [h1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index iss _ rows _ row h1.1 $$ [$Hrows] as -
    · ipureintro; rw [eq]; exact Hrow
    simp only [h3, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index cut _ _ _ c h3.1 $$ [$Hcutsl] as Hcutsl
    · ipureintro; rw [eq]; exact hcw
    simp only [h2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index row _ ptrs _ ptr h2.1 $$ [$Hptrs] as Hptrs
    · ipureintro; rw [eq2]; exact Hptr.1
    have hstep : cutBounds ((ws.set (sint.Z q).toNat (c + W32 1)).map sint.Z) :=
      cutBounds_step ws _ c hcw Hc Hb
    have h3' : 0 ≤ sint.Z (W64 (sint.Z q)) ∧ sint.Z (W64 (sint.Z q)) < ws.length := by
      have := hq.1; have := hq.2; rw [hwl]; ep_n; unfold nR at *; constructor <;> word
    wp_if_destruct
    · -- COMMITTED
      ihave HP := Hback $$ Hy
      ihave Hins := Hclose $$ %ptr %(P ⟨(sint.Z q).toNat, (sint.Z (c + W32 1)).toNat⟩) [Hptrs] HP
      · rw [hpset]; iexact Hptrs
      rw [updP_self]
      cleanup_bool_decide
      simp only [h3, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index cut _ _ _ c h3.1 $$ [$Hcutsl] as Hcutsl
      · ipureintro; rw [eq]; exact hcw
      simp only [h3, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index $$ [$Hcutsl] as Hcutsl
      · ipureintro; exact h3'
      wp_for_post
      iframe
      iexists ws.set (sint.Z q).toNat (c + W32 1)
      rw [eq]
      iframe Hcutsl
      ipureintro; exact hstep
    · -- not COMMITTED: test EXECUTED
      simp only [h1, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index iss _ rows _ row h1.1 $$ [$Hrows] as -
      · ipureintro; rw [eq]; exact Hrow
      simp only [h3, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index cut _ _ _ c h3.1 $$ [$Hcutsl] as Hcutsl
      · ipureintro; rw [eq]; exact hcw
      simp only [h2, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index row _ ptrs _ ptr h2.1 $$ [$Hptrs] as Hptrs
      · ipureintro; rw [eq2]; exact Hptr.1
      cleanup_bool_decide
      ihave HP := Hback $$ Hy
      ihave Hins := Hclose $$ %ptr %(P ⟨(sint.Z q).toNat, (sint.Z (c + W32 1)).toNat⟩) [Hptrs] HP
      · rw [hpset]; iexact Hptrs
      rw [updP_self]
      wp_if_destruct
      · try wp_auto
        simp only [h3, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index cut _ _ _ c h3.1 $$ [$Hcutsl] as Hcutsl
        · ipureintro; rw [eq]; exact hcw
        simp only [h3, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index $$ [$Hcutsl] as Hcutsl
        · ipureintro; exact h3'
        wp_for_post
        iframe
        iexists ws.set (sint.Z q).toNat (c + W32 1)
        rw [eq]
        iframe Hcutsl
        ipureintro; exact hstep
      · -- neither: the scan stops
        cleanup_bool_decide
        wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked $HR]
        iapply HΦ
        iframe Hins
        iexists cut, ws.map sint.Z; iframe Hcutf
        isplitl [Hcutsl]
        · unfold ownI32s; iexists ws; iframe Hcutsl; ipureintro; rfl
        · ipureintro; exact Hc

/-- `updateCommitted(q)` over the representation's rows (`instBounds`: no instance in a row's last
slot). -/
theorem wp_updateCommitted (γ : EpNames) (i : Nat) (r rr : Loc) (L : List GoString) (p : FwPtrs)
    (Rext : IProp GF) (q : w32) (hq : 0 ≤ sint.Z q ∧ sint.Z q < nR)
    (inst : InstId → Option (InstRec WCmd)) (log : List InstId) (hib : instBounds inst) :
    {{ pkgInit_epaxos (GF := GF) ∗ efld r go!"Replica" ↦□ rr ∗ isReplicaFw γ rr i L p Rext ∗
        repInsts γ i r inst log ∗ repCut r }}
      (App (Val (r @!! go.GoType.PointerType epaxos.Replica.ty @!! go!"updateCommitted"))
        (Val #q))
    {{ RET #(); repInsts γ i r inst log ∗ repCut r }} := by
  iintro %Φ ⟨#Hinit, #Hrr, #Hfw, Hins, Hcut⟩ HΦ
  ihave Hins := (repInsts_P γ i r inst log).1 $$ Hins
  wp_apply wp_updateCommittedP γ i r rr L p Rext q hq _ (instAtP_slot γ i inst log hib)
    $$ [$Hinit $Hrr $Hfw $Hins $Hcut] as ⟨Hins, Hcut⟩
  iapply HΦ
  iframe Hcut
  iapply (repInsts_P γ i r inst log).2
  iexact Hins

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
