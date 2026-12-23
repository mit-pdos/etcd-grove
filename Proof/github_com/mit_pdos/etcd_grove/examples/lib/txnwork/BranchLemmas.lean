/-
Lean-first (no Rocq counterpart).

# txnwork: the lemmas of `branchOk`'s proof

- `boStepL`, `branchOkL_unfold`: `branchOkL`'s first loop as a fold of `boStepL`;
- `WsOk`: a `wset` whose deleted ranges' keys and ends have one length (what `covers` needs), kept by
  `unionL` and holding of every `branchOkL` result (`branchOkL_ok`);
- `wset_elem_acc`, `wset_puts_acc`: an element of a read-only slice of `wset`s, and its `puts` field.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RunLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section pure
variable [GooseExts]

/-- One iteration of `branchOk`'s first loop, on the operation `op` of a branch at place `fr`. -/
def boStepL (x : InM) (fr : Int) (acc : Option (List WSetM)) (op : TOp) : Option (List WSetM) :=
  acc.bind fun items =>
    if op.Kind' = W64 1 then some (items ++ [⟨[op.Key'], [], []⟩])
    else if op.Kind' = W64 2 then some (items ++ [⟨[], [op.Key'], [op.End']⟩])
    else if op.Kind' = W64 3 then
      if (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).2 &&
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).2 then
        some (items ++ [unionL (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).1
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).1])
      else none
    else some items

/-- `branchOkL`'s result from its items. -/
def boFin (items : Option (List WSetM)) : WSetM × Bool :=
  match items with
  | none => (zW, false)
  | some items => if pairsBad items then (zW, false) else (items.foldl unionL zW, true)

theorem branchOkL_unfold (x : InM) (fr : Int) (ops : List TOp) :
    branchOkL x fr ops = boFin (ops.foldl (boStepL x fr) (some [])) := by
  rw [branchOkL]
  exact congrArg boFin (foldl_attach_val ops (boStepL x fr) (some []))

theorem foldl_boStepL_none (x : InM) (fr : Int) (l : List TOp) :
    l.foldl (boStepL x fr) none = none := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [boStepL] using ih

/-- A `wset` whose deleted ranges' keys and ends have one length. -/
def WsOk (w : WSetM) : Prop := w.delKeys.length = w.delEnds.length

theorem wsOk_zW : WsOk zW := rfl

theorem wsOk_union (a b : WSetM) (ha : WsOk a) (hb : WsOk b) : WsOk (unionL a b) := by
  unfold WsOk at *; simp [unionL, ha, hb]

theorem wsOk_foldl_union (l : List WSetM) (b : WSetM) (hb : WsOk b) (hl : ∀ w ∈ l, WsOk w) :
    WsOk (l.foldl unionL b) :=
  foldl_inv WsOk unionL l b hb (fun b a ha hb => wsOk_union b a hb (hl a ha))

theorem branchOkL_ok (x : InM) (fr : Int) (ops : List TOp) : WsOk (branchOkL x fr ops).1 := by
  induction hn : brMeasure x fr ops using Nat.strongRecOn generalizing fr ops with
  | _ n IH =>
  rw [branchOkL_unfold]
  have hall : ∀ items, ops.foldl (boStepL x fr) (some []) = some items → ∀ w ∈ items, WsOk w := by
    have := foldl_inv (fun acc : Option (List WSetM) => ∀ items, acc = some items → ∀ w ∈ items, WsOk w)
      (boStepL x fr) ops (some []) (by intro items h; cases h; simp)
      (by
        intro b op hop hb items hit
        cases b with
        | none => simp [boStepL] at hit
        | some its =>
          have hb' := hb its rfl
          simp only [boStepL, Option.bind_some] at hit
          split at hit
          · cases hit; intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl
            · exact hb' w hw
            · rfl
          split at hit
          · cases hit; intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl
            · exact hb' w hw
            · rfl
          split at hit
          · split at hit
            · cases hit; intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact hb' w hw
              · have hne : ops ≠ [] := List.ne_nil_of_mem hop
                exact wsOk_union _ _
                  (IH _ (by rw [← hn]; exact brMeasure_lt x fr _ ops hne _ (Or.inl rfl)) _ _ rfl)
                  (IH _ (by rw [← hn]; exact brMeasure_lt x fr _ ops hne _ (Or.inr rfl)) _ _ rfl)
            · cases hit
          · cases hit; exact hb')
    exact this
  unfold boFin
  split
  · exact wsOk_zW
  · rename_i items h
    split
    · exact wsOk_zW
    · exact wsOk_foldl_union items zW wsOk_zW (hall items h)

theorem foldl_boStepL_ok (x : InM) (fr : Int) (l : List TOp) (acc : Option (List WSetM))
    (h : ∀ items, acc = some items → ∀ w ∈ items, WsOk w) :
    ∀ items, l.foldl (boStepL x fr) acc = some items → ∀ w ∈ items, WsOk w := by
  apply foldl_inv (fun acc : Option (List WSetM) => ∀ items, acc = some items → ∀ w ∈ items, WsOk w)
    (boStepL x fr) l acc h
  intro b op _ hb items hit
  cases b with
  | none => simp [boStepL] at hit
  | some its =>
    have hb' := hb its rfl
    simp only [boStepL, Option.bind_some] at hit
    split at hit
    · cases hit; intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hb' w hw
      · rfl
    split at hit
    · cases hit; intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hb' w hw
      · rfl
    split at hit
    · split at hit
      · cases hit; intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hb' w hw
        · exact wsOk_union _ _ (branchOkL_ok _ _ _) (branchOkL_ok _ _ _)
      · cases hit
    · cases hit; exact hb'

/-- Whether item `i` has a put covered by one of the items before `l` other than itself. -/
def rowBadL (items : List WSetM) (i l : Nat) : Bool :=
  (List.range l).any fun j => decide (i ≠ j) && (items.getD i zW).puts.any (coversL (items.getD j zW))

theorem rangeAny_succ (f : Nat → Bool) (k : Nat) :
    (List.range (k + 1)).any f = ((List.range k).any f || f k) := by
  simp [List.range_succ, List.any_append]

theorem pairsBad_eq (items : List WSetM) :
    pairsBad items = (List.range items.length).any fun i => rowBadL items i items.length := rfl

theorem pairsBad_of (items : List WSetM) (k l q : Nat) (p : GoString) (hk : k < items.length)
    (hl : l < items.length) (hkl : k ≠ l) (hp : (items.getD k zW).puts[q]? = some p)
    (hc : coversL (items.getD l zW) p = true) : pairsBad items = true := by
  simp only [pairsBad, List.any_eq_true, List.mem_range]
  refine ⟨k, hk, l, hl, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨hkl, p, List.mem_of_getElem? hp, hc⟩

end pure

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The zero `wset` holds `zW`. -/
theorem wsetOwn_zero : ⊢ wsetOwn (GF := GF) (zero_val wset) zW := by
  rw [show (zero_val wset) = ({ puts' := slice.nil, delKeys' := slice.nil, delEnds' := slice.nil } : wset) from rfl]
  iunfold wsetOwn
  simp only [zW]
  isplit
  · iapply ownSlice_nil
  isplit
  · iapply ownSlice_nil
  · iapply ownSlice_nil

/-- A `wset` literal of another's deleted ranges. -/
theorem wsetOwn_dels (w : wset) (wm : WSetM) :
    wsetOwn (GF := GF) w wm ⊢
      wsetOwn ({ puts' := slice.nil, delKeys' := w.delKeys', delEnds' := w.delEnds' } : wset) ⟨[], wm.delKeys, wm.delEnds⟩ := by
  iintro #H
  iunfold wsetOwn at H
  icases H with ⟨-, #Hk, #He⟩
  iunfold wsetOwn
  isplit
  · iapply ownSlice_nil
  isplit
  · iexact Hk
  · iexact He

/-- An element of a read-only slice of `wset`s. -/
theorem wset_elem_acc (sl : GoSlice) (ws : List wset) (i : Int) (a : wset)
    (hi : 0 ≤ i) (ha : ws[i.toNat]? = some a) :
    (sl ↦*□ ws : IProp GF) ⊢ sliceIndexRef wset i sl ↦□ a := by
  iintro #Hs
  icases elem_acc_self sl ws DFrac.discard i a hi ha $$ Hs with ⟨He, -⟩
  iexact He

/-- The `puts` field of an element of a read-only slice of `wset`s. -/
theorem wset_puts_acc (sl : GoSlice) (ws : List wset) (i : Int) (a : wset)
    (hi : 0 ≤ i) (ha : ws[i.toNat]? = some a) :
    (sl ↦*□ ws : IProp GF) ⊢ (sliceIndexRef wset i sl).[wset, go!"puts"] ↦□ a.puts' := by
  iintro #Hs
  ihave #He := wset_elem_acc sl ws i a hi ha $$ Hs
  icases (AccessStrict.access_strict
      (A := (sliceIndexRef wset i sl).[wset, go!"puts"] ↦□ a.puts')
      (A' := (sliceIndexRef wset i sl).[wset, go!"puts"] ↦□ a.puts')
      (P := sliceIndexRef wset i sl ↦□ a)) $$ He with ⟨He, -⟩
  iexact He

end heap

end etcd_txnlin
end EtcdGrove
end Perennial
