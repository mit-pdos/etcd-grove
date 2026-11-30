/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/examples/hr3/run.lean (241f27e),
`inmem_isLogStore`.
-/
/-
`*InmemStore` as raft's log store (`isLogStore`, `iface/Stores.lean`), its contents `inmemLogs γs`, from
the methods' specs (hypotheses): the store's specs are the contract's clauses.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.InmemStore__LastIndex
public import Dsverify.Spec.github_com.hashicorp.raft.InmemStore__FirstIndex
public import Dsverify.Spec.github_com.hashicorp.raft.InmemStore__GetLog
public import Dsverify.Spec.github_com.hashicorp.raft.InmemStore__StoreLogs
public import Dsverify.Spec.github_com.hashicorp.raft.InmemStore__StoreLog
public import Dsverify.Spec.github_com.hashicorp.raft.InmemStore__DeleteRange

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft

open proto

/-! ## A fresh store's `lowIndex` (#68 H2b, helper bt) -/

/-- **`lowIndex` of a store written only by stores since its creation**: `0` with no entry, otherwise the index
of an entry (the first one stored). -/
def loFresh (A : LogAbs) (lo : w64) : Prop :=
  (lo = W64 0 ∧ A.m = ∅) ∨ (lo ≠ W64 0 ∧ (A.m.lookup (uint.nat lo)).isSome)

theorem loFresh_store (A : LogAbs) (lo : w64) (first : Nat) (es : RLog) (h1 : 1 ≤ first)
    (h2 : first + es.length ≤ 2 ^ 64) (h : loFresh A lo) : loFresh (A.store first es) (loStore lo first es) := by
  cases es with
  | nil =>
    have hl : loStore lo first [] = lo := by unfold loStore; rw [if_neg (fun h => h.2 rfl)]
    rw [hl]
    exact h
  | cons e es =>
    have hm := fun k => LogAbs.lookup_ins A.m first (e :: es) k
    have hf : uint.nat (W64 (first : Int)) = first := by
      simp only [List.length_cons] at h2; word
    right
    rcases h with ⟨rfl, -⟩ | ⟨hlo, hs⟩
    · have hl : loStore (W64 0) first (e :: es) = W64 (first : Int) := by
        unfold loStore; rw [if_pos ⟨rfl, List.cons_ne_nil _ _⟩]
      rw [hl]
      refine ⟨fun h => by have := congrArg uint.nat h; rw [hf] at this; simp at this; omega, ?_⟩
      show ((LogAbs.ins A.m first (e :: es)).lookup _).isSome
      rw [hm, hf, if_pos ⟨Nat.le_refl _, by simp⟩, Nat.sub_self]
      rfl
    · have hl : loStore lo first (e :: es) = lo := by unfold loStore; rw [if_neg (fun h => hlo h.1)]
      rw [hl]
      refine ⟨hlo, ?_⟩
      show ((LogAbs.ins A.m first (e :: es)).lookup _).isSome
      rw [hm]
      split
      · rename_i hr
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      · exact hs

/-- The bootstrapped store's `lowIndex` is `1`. -/
theorem loFresh_genesis (g : Entry) (lo : w64) (h : loFresh (LogAbs.empty.store 1 [g]) lo) : lo = W64 1 := by
  have hm := fun k => LogAbs.lookup_ins LogAbs.empty.m 1 [g] k
  rcases h with ⟨-, hA⟩ | ⟨hlo, hs⟩
  · exfalso
    have := hm 1
    rw [if_pos ⟨Nat.le_refl _, by simp⟩] at this
    have h1 : (LogAbs.empty.store 1 [g]).m.lookup 1 = none := by rw [hA]; rfl
    rw [show (LogAbs.empty.store 1 [g]).m = LogAbs.ins LogAbs.empty.m 1 [g] from rfl] at h1
    rw [h1] at this
    simp at this
  · rw [show (LogAbs.empty.store 1 [g]).m = LogAbs.ins LogAbs.empty.m 1 [g] from rfl, hm] at hs
    split at hs
    · rename_i hr
      simp only [List.length_singleton] at hr
      apply BitVec.eq_of_toNat_eq
      simp only [uint.nat] at hr
      have : lo.toNat = 1 := by omega
      rw [this]; rfl
    · simp [LogAbs.empty] at hs

section iface
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- **`*InmemStore` is a log store**, its contents `inmemLogsR γs Rb` (#68 H2b, helper bt: with a property `Rb`
of the contents and `lowIndex`, which every write keeps: a store keeps it (`hst`), a delete the window `Wl`
allows does (`hdel`)). -/
theorem inmem_isLogStoreR
    (wp_LastIndex : github_com.hashicorp.raft.InmemStore.LastIndex.spec (GF := GF) (hG := hG))
    (wp_FirstIndex : github_com.hashicorp.raft.InmemStore.FirstIndex.spec (GF := GF) (hG := hG))
    (wp_GetLog : github_com.hashicorp.raft.InmemStore.GetLog.spec (GF := GF) (hG := hG))
    (wp_StoreLogs : github_com.hashicorp.raft.InmemStore.StoreLogs.spec (GF := GF) (hG := hG))
    (wp_StoreLog : github_com.hashicorp.raft.InmemStore.StoreLog.spec (GF := GF) (hG := hG))
    (wp_DeleteRange : github_com.hashicorp.raft.InmemStore.DeleteRange.spec (GF := GF) (hG := hG))
    (γs : InmemNames) (i : Loc) (Wl : LogOp → IProp GF) (Rb : LogAbs → w64 → Prop)
    (hst : ∀ A lo first es, 1 ≤ first → first + es.length ≤ 2 ^ 64 → Rb A lo →
      Rb (A.store first es) (loStore lo first es))
    (hdel : ∀ main (mn mx : Nat), Wl (.del main mn mx) ⊢
      ⌜∀ A lo hi' lo', Rb A lo → Rb (A.delete mn mx hi') lo'⌝ ∗ Wl (.del main mn mx)) :
    isInmemStore (GF := GF) γs i ⊢
      isLogStore (interface.mk (go.GoType.PointerType InmemStore.ty) #i) (inmemLogsR γs Rb) Wl := by
  iintro #His
  ihave #Hinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ [His]
  · unfold isInmemStore; iNamed His; iexact Hinit
  unfold isLogStore
  isplitr
  · imodintro
    iintro %tid %Φ Htok HAU
    iapply (wp_LastIndex γs i tid) $$ [Htok] [HAU]
    · iframe; iframe #
    iintro Hnc
    imod HAU $$ Hnc with ⟨Hnc, HAU⟩
    imodintro
    iframe Hnc
    inext
    icases HAU with ⟨%A, HL, Hclose⟩
    iunfold inmemLogsR at HL
    icases HL with ⟨%lo, HL, %hR⟩
    iexists A, lo
    iframe HL
    iintro HL
    iapply Hclose
    iunfold inmemLogsR
    iexists lo
    iframe HL
    ipureintro; exact hR
  isplitr
  · imodintro
    iintro %tid %Φ Htok HΦ
    iapply (wp_FirstIndex γs i tid) $$ [Htok] [HΦ]
    · iframe; iframe #
    iright
    iexact HΦ
  isplitr
  · imodintro
    iintro %idx %ptr %lv0 %tid %Φ Hptr Htok HAU
    iapply (wp_GetLog γs i idx ptr lv0 tid) $$ [Hptr Htok] [HAU]
    · iframe; iframe #
    iintro Hnc
    imod HAU $$ Hnc with ⟨Hnc, HAU⟩
    imodintro
    iframe Hnc
    inext
    icases HAU with ⟨%A, HL, Hclose⟩
    iunfold inmemLogsR at HL
    icases HL with ⟨%lo, HL, %hR⟩
    iexists A, lo
    iframe HL
    iintro HL
    iapply Hclose
    iunfold inmemLogsR
    iexists lo
    iframe HL
    ipureintro; exact hR
  isplitr
  · -- no window: `W` goes to the atomic update at once
    imodintro
    iintro %sl %dq %ptrs %first %es %Φ %Hlen Hsl Hptrs HW HAU
    iapply (wp_StoreLogs γs i sl dq ptrs first es) $$ [Hsl Hptrs] [HW HAU]
    · iframe; iframe #; ipureintro; exact ⟨Hlen.2.1, by omega, Hlen.1⟩
    iintro Hnc
    imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
    imodintro
    iframe Hnc
    inext
    icases HAU with ⟨%A, HL, Hclose⟩
    iunfold inmemLogsR at HL
    icases HL with ⟨%lo, HL, %hR⟩
    iexists A, lo
    iframe HL
    iintro HL
    iapply Hclose
    iunfold inmemLogsR
    iexists loStore lo first es
    iframe HL
    ipureintro; exact hst A lo first es Hlen.1 (by omega) hR
  isplitr
  · imodintro
    iintro %p %first %e %Φ %Hf #Hp HW HAU
    iapply (wp_StoreLog γs i p first e) $$ [] [HW HAU]
    · iframe #; ipureintro; exact ⟨Hf.2, Hf.1⟩
    iintro Hnc
    imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
    imodintro
    iframe Hnc
    inext
    icases HAU with ⟨%A, HL, Hclose⟩
    iunfold inmemLogsR at HL
    icases HL with ⟨%lo, HL, %hR⟩
    iexists A, lo
    iframe HL
    iintro HL
    iapply Hclose
    iunfold inmemLogsR
    iexists loStore lo first [e]
    iframe HL
    ipureintro; exact hst A lo first [e] Hf.1 (by rw [List.length_singleton]; omega) hR
  isplitr
  · imodintro
    iintro %main %mn %mx %Φ %Hmx HW HAU
    ihave ⟨%hd, HW⟩ := hdel main (uint.nat mn) (uint.nat mx) $$ HW
    iapply (wp_DeleteRange γs i mn mx) $$ [] [HW HAU]
    · iframe #; ipureintro; exact Hmx
    iintro Hnc
    imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
    imodintro
    iframe Hnc
    inext
    icases HAU with ⟨%A, HL, Hclose⟩
    iunfold inmemLogsR at HL
    icases HL with ⟨%lo, HL, %hR⟩
    iexists A, lo
    iframe HL
    iintro %hi' %lo' HL
    iapply Hclose
    iunfold inmemLogsR
    iexists lo'
    iframe HL
    ipureintro; exact hd A lo hi' lo' hR
  · -- `*InmemStore` is not a `CommitTrackingLogStore`
    ileft
    ipureintro
    go_type_set

/-- (helper bt) **A window family allowing stores only** (the bootstrap's: its writes are stores). -/
def storesOnly : LogOp → IProp GF
  | .store _ _ => iprop(True)
  | .del _ _ _ => iprop(False)

/-- **`*InmemStore` is a log store**, its contents `inmemLogs γs`. -/
theorem inmem_isLogStore
    (wp_LastIndex : github_com.hashicorp.raft.InmemStore.LastIndex.spec (GF := GF) (hG := hG))
    (wp_FirstIndex : github_com.hashicorp.raft.InmemStore.FirstIndex.spec (GF := GF) (hG := hG))
    (wp_GetLog : github_com.hashicorp.raft.InmemStore.GetLog.spec (GF := GF) (hG := hG))
    (wp_StoreLogs : github_com.hashicorp.raft.InmemStore.StoreLogs.spec (GF := GF) (hG := hG))
    (wp_StoreLog : github_com.hashicorp.raft.InmemStore.StoreLog.spec (GF := GF) (hG := hG))
    (wp_DeleteRange : github_com.hashicorp.raft.InmemStore.DeleteRange.spec (GF := GF) (hG := hG))
    (γs : InmemNames) (i : Loc) (Wl : LogOp → IProp GF) :
    isInmemStore (GF := GF) γs i ⊢
      isLogStore (interface.mk (go.GoType.PointerType InmemStore.ty) #i) (inmemLogs γs) Wl :=
  inmem_isLogStoreR wp_LastIndex wp_FirstIndex wp_GetLog wp_StoreLogs wp_StoreLog wp_DeleteRange γs i Wl
    (fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => by iintro H; iframe H; ipureintro; intros; trivial)

end iface

end github_com.hashicorp.raft

end Perennial
