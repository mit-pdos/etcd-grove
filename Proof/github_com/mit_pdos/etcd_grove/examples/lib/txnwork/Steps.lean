/-
Lean-first (no Rocq counterpart).

# txnwork: the Go model's configurations, and the porcupine model they represent (kv scw, 2026-12-05)

`Model()` keeps a state as a list of configurations (`mcfg`), each a store and the failed writes
that may still take effect (`pend`, a list of `Input`s). Here are the pure forms of `step`,
`addConfig`, `Step`'s loops and `closure`'s successors (`GCfg`, `stepL`, `addConfigL`, `stepAllL`,
`succAt`), and the sequential model they represent:

- `TS`: the store with failed writes (`PendModel.lean`'s `PendSpec`: `mstepL`, `isWriteL`, the
  initial store `gSt0`, empty at revision `1`), whose configurations (`PCfg`) and late effects
  (`PSilent`, `PReach`) are `PendModel.lean`'s;
- `TStep`: one operation on a configuration, as `PendModel.lean`'s `PStep` but for the answer: a
  call that returned no error took effect and answered **an output `outEqualL` accepts against
  the model's** (not the model's output itself: a range sorted by another target than the key
  may order ties, and choose among the ties at its limit, in any way, `rangeMatchL`); a refusal
  (`Fail`) is such an answer too; a failed write becomes pending, a failed read does nothing;
- `tpost`, `tSeq`: the model's state is the set of configurations the history may have reached;
  `tM dec`, the model on porcupine's operations through a decoder.

A Go state represents a model state (`GOk gs S`): `S` is what its configurations reach by late
effects (`reachOf`; `Step` adds the ones it needs, `closure` up to the answer's revision);
`Bounded n g` is what a configuration of
a value made by `n` steps keeps (a store sorted by key, its revision and pending writes at most
`n`, its pending writes of the workload's size).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.PendModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.anishathalye.porcupine.Theory
open Classical

section go
variable [GooseExts]

/-- A configuration (`mcfg`): a store and the pending writes. -/
structure GCfg where
  st : GSt
  pend : List InM

/-- `cmpConfig`'s order: the store, then the pending inputs (by length, then one by one). -/
def cmpCfgO : GCfg → GCfg → Ordering :=
  compareLex (cmpOn GCfg.st cmpStO) (cmpOn GCfg.pend (cmpLenLex cmpInO))

instance : Std.TransCmp cmpCfgO := by unfold cmpCfgO; infer_instance

instance : Std.LawfulEqCmp cmpCfgO where
  compare_self {a} := Std.ReflCmp.compare_self (cmp := cmpCfgO)
  eq_of_compare {a b} h := by
    simp only [cmpCfgO, compareLex_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases a; cases b
    simp only [GCfg.mk.injEq]
    exact ⟨cmpOn_eq h1, cmpOn_eq h2⟩

/-- A state's configurations sorted by `cmpCfgO`, without duplicates (what `addConfig` keeps). -/
def CfgSorted (gs : List GCfg) : Prop := gs.Pairwise (fun a b => cmpCfgO a b = .lt)

/-- `g` inserted into `gs` before the first configuration not below it. -/
def insCfgL : List GCfg → GCfg → List GCfg
  | [], g => [g]
  | h :: t, g => if cmpCfgO h g = .lt then h :: insCfgL t g else g :: h :: t

/-- `addConfig(s, c)` on a sorted `s`: `s`, or `s` with `c` inserted in order if no configuration
of `s` equals it. -/
def addConfigL (gs : List GCfg) (g : GCfg) : List GCfg := if g ∈ gs then gs else insCfgL gs g

/-- Where `insertPend(pend, in)` puts `in`: after the inputs before the first not below it
(`cmpInput`). -/
def pendIdx (ms : List InM) (x : InM) : Nat := ms.findIdx fun p => cmpInO p x != .lt

/-- `insertPend(pend, in)`: `in` among the pending inputs, in `cmpInput`'s order if they are. -/
def insertPendL (ms : List InM) (x : InM) : List InM :=
  ms.take (pendIdx ms x) ++ x :: ms.drop (pendIdx ms x)

/-- `step(c, in, out)`: a failed write becomes pending (`insertPend`: in order), a failed read does
nothing; else the model's step, if `outEqual` accepts the output against the model's. -/
def stepL (g : GCfg) (x : InM) (y : OutM) : List GCfg :=
  if y.err then (if isWriteL x then [⟨g.st, insertPendL g.pend x⟩] else [g])
  else
    let q := mrunL x g.st
    if outEqualL x q.2.2 y q.2.1 then [⟨q.1, g.pend⟩] else []

/-- `Step`'s inner loop, over one configuration's steps. -/
def stepOneL (x : InM) (y : OutM) (acc : List GCfg) (g : GCfg) : List GCfg :=
  (stepL g x y).foldl addConfigL acc

/-- `Step`'s loops, before `closure`. -/
def stepAllL (gs : List GCfg) (x : InM) (y : OutM) : List GCfg :=
  gs.foldl (stepOneL x y) []

/-- `removeAt(pend, i)`. -/
def removeAtL (es : List InM) (i : Nat) : List InM := es.take i ++ es.drop (i + 1)

/-- The empty input (`Input{}`: a range of the empty key). -/
def zIn : InM := ⟨W64 0, [], [], [], W64 0, ⟨W64 0, W64 0, W64 0, false⟩, [], [], [], [], false⟩

/-- The `i`-th pending input of `g` (a default past the end). -/
def pendAt (g : GCfg) (i : Nat) : InM := g.pend.getD i zIn

/-- The configuration `closure` pushes for `g`'s `i`-th pending input: it takes effect. -/
def succAt (g : GCfg) (i : Nat) : GCfg := ⟨(mstepL (pendAt g i) g.st).1, removeAtL g.pend i⟩

/-- The configurations `closure` pushes for `g`'s first `j` pending inputs. -/
def succsUpTo (g : GCfg) (j : Nat) : List GCfg := (List.range j).map (succAt g)

/-- The initial store: empty, at revision `1` (`Model`'s `Init`). -/
def gSt0 : GSt := ⟨[], W64 1⟩

/-- The initial configuration. -/
def gInit : GCfg := ⟨gSt0, []⟩

/-! ## The model -/

/-- **The store with failed writes** (see the file header). -/
def TS : linkv.PendSpec GSt InM OutM where
  init := gSt0
  step := mstepL
  isWrite := isWriteL

/-- A configuration's model configuration. -/
abbrev MC := linkv.PCfg GSt InM

/-- **One operation on a configuration** (see the file header): `PendModel.lean`'s `PStep` with the
answer accepted by `outEqualL`. -/
inductive TStep : MC → InM → linkv.Ans OutM → MC → Prop where
  | ok (c : MC) (i : InM) (o : OutM)
      (h : outEqualL i (mrunL i c.st).2.2 o (mrunL i c.st).2.1 = true) :
      TStep c i (.ok o) ⟨(mrunL i c.st).1, c.pend⟩
  | errW (c : MC) (i : InM) (h : isWriteL i = true) : TStep c i .err ⟨c.st, i :: c.pend⟩
  | errR (c : MC) (i : InM) (h : isWriteL i = false) : TStep c i .err c

/-- The configurations after `(i, o)` from `S`. -/
def tpost (S : linkv.PSet GSt InM) (i : InM) (o : linkv.Ans OutM) : linkv.PSet GSt InM :=
  fun c' => ∃ c₀ c c₁, S c₀ ∧ linkv.PReach TS c₀ c ∧ TStep c i o c₁ ∧ linkv.PReach TS c₁ c'

/-- **The sequential model** on abstract operations. -/
def tSeq : SeqModel (linkv.PSet GSt InM) (InM × linkv.Ans OutM) where
  init := linkv.pInit TS
  step S io := if ∃ c, tpost S io.1 io.2 c then some (tpost S io.1 io.2) else none

/-- **The model on porcupine's operations** `α`, through the decoder `dec`. -/
def tM {α : Type} (dec : α → Option (InM × linkv.Ans OutM)) : SeqModel (linkv.PSet GSt InM) α where
  init := linkv.pInit TS
  step S a := (dec a).bind (tSeq.step S)

/-! ## The representation -/

/-- A configuration's model configuration. -/
def absCfg (g : GCfg) : MC := ⟨g.st, g.pend⟩

/-- The same store, and the same pending inputs up to order. -/
def CfgEquiv (a b : MC) : Prop := a.st = b.st ∧ a.pend.Perm b.pend

/-- The set a Go state represents: the configurations its own reach by late effects (pending
writes taking effect, `PReach`; up to the order of the pending writes, a `PReach` step too). -/
def reachOf (gs : List GCfg) : linkv.PSet GSt InM := fun c => ∃ g ∈ gs, linkv.PReach TS (absCfg g) c

/-- The Go state `gs` represents `S`. -/
def GOk (gs : List GCfg) (S : linkv.PSet GSt InM) : Prop := S = reachOf gs

/-- `maxRev(out)`: the highest revision a configuration may be at to answer an output with `Fail`
`fail` and `Rev` `rev`: `rev` unless a refusal (any: the largest `int64`). -/
def maxRevL (fail rev : w64) : w64 := if fail ≠ W64 0 then W64 9223372036854775807 else rev

/-- A configuration's revision is at most `m` (signed, as `closure`'s `st.rev <= max`). -/
def RevLe (m : w64) (c : MC) : Prop := sint.Z c.st.rev ≤ sint.Z m

/-- What `closure(s, max)` returns of the configurations `gs` of `s`: configurations reached from
`gs`, and (up to equivalence) every configuration reached from `gs` at a revision at most `m`. -/
def ClosureOk (gs out : List GCfg) (m : w64) : Prop :=
  (∀ g' ∈ out, ∃ g ∈ gs, linkv.PReach TS (absCfg g) (absCfg g')) ∧
  (∀ g ∈ gs, ∀ c, linkv.PReach TS (absCfg g) c → RevLe m c → ∃ g' ∈ out, CfgEquiv (absCfg g') c)

/-- A store sorted strictly by key (what `find`'s binary search needs), of workload keys. -/
def GoodSt (st : GSt) : Prop := KeysSorted st.kvs ∧ ∀ e ∈ st.kvs, e.key' ∈ wksL

/-- The invariant of a configuration of a value made by `n` steps (see the file header). -/
def Bounded (n : Nat) (g : GCfg) : Prop :=
  GoodSt g.st ∧ (∀ p ∈ g.pend, WorkIn p) ∧ uint.nat g.st.rev + g.pend.length ≤ n

/-! ## `addConfig` -/

theorem mem_insCfgL (gs : List GCfg) (g h : GCfg) : h ∈ insCfgL gs g ↔ h ∈ gs ∨ h = g := by
  induction gs with
  | nil => simp [insCfgL]
  | cons a t ih =>
    unfold insCfgL
    split
    · simp only [List.mem_cons, ih]; exact or_assoc.symm
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h1 | h1)
        · exact Or.inr rfl
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
      · rintro ((h1 | h1) | rfl)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
        · exact Or.inl rfl

theorem length_insCfgL (gs : List GCfg) (g : GCfg) : (insCfgL gs g).length = gs.length + 1 := by
  induction gs with
  | nil => rfl
  | cons a t ih => unfold insCfgL; split <;> simp [ih]

theorem mem_addConfigL (gs : List GCfg) (g h : GCfg) :
    h ∈ addConfigL gs g ↔ h ∈ gs ∨ h = g := by
  unfold addConfigL
  split
  · next hg => constructor
               · exact Or.inl
               · rintro (h1 | rfl) <;> assumption
  · exact mem_insCfgL gs g h

theorem length_addConfigL (gs : List GCfg) (g : GCfg) :
    (addConfigL gs g).length = if g ∈ gs then gs.length else gs.length + 1 := by
  unfold addConfigL; split
  · rfl
  · exact length_insCfgL gs g

/-- Inserting a configuration not in a sorted list keeps it sorted. -/
theorem sorted_insCfgL (gs : List GCfg) (g : GCfg) (hs : CfgSorted gs) (hg : g ∉ gs) :
    CfgSorted (insCfgL gs g) := by
  induction gs with
  | nil => simp [insCfgL, CfgSorted]
  | cons a t ih =>
    unfold CfgSorted at hs ⊢
    rw [List.pairwise_cons] at hs
    have hga : g ≠ a := fun e => hg (e ▸ List.mem_cons_self)
    have hgt : g ∉ t := fun e => hg (List.mem_cons_of_mem a e)
    unfold insCfgL
    split
    · next hlt =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih hs.2 hgt⟩
      intro b hb
      rcases (mem_insCfgL t g b).1 hb with hb | rfl
      · exact hs.1 b hb
      · exact hlt
    · next hlt =>
      have hag : cmpCfgO g a = .lt := by
        cases hc : cmpCfgO a g with
        | lt => exact absurd hc hlt
        | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare hc).symm hga
        | gt => exact Std.OrientedCmp.gt_iff_lt.1 hc
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, hs.1, hs.2⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hag
      · exact Std.TransCmp.lt_trans hag (hs.1 b hb)

theorem sorted_addConfigL (gs : List GCfg) (g : GCfg) (hs : CfgSorted gs) :
    CfgSorted (addConfigL gs g) := by
  unfold addConfigL; split
  · exact hs
  · next hg => exact sorted_insCfgL gs g hs hg

theorem sorted_foldl_addConfigL (l acc : List GCfg) (hs : CfgSorted acc) :
    CfgSorted (l.foldl addConfigL acc) := by
  induction l generalizing acc with
  | nil => exact hs
  | cons g l ih => exact ih _ (sorted_addConfigL acc g hs)

/-- In a sorted state, an earlier configuration is below a later one. -/
theorem CfgSorted.lt {gs : List GCfg} (hs : CfgSorted gs) {i j : Nat} {x y : GCfg} (hij : i < j)
    (hx : gs[i]? = some x) (hy : gs[j]? = some y) : cmpCfgO x y = .lt := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact List.pairwise_iff_getElem.1 hs i j hi hj hij

/-- `addConfig`'s shifting loop: the list with `x` at `j`. -/
theorem set_at_take_drop {α : Type} (l : List α) (j : Nat) (x v : α) (h : j ≤ l.length) :
    (l.take j ++ x :: l.drop j).set j v = l.take j ++ v :: l.drop j := by
  rw [List.set_append_right _ _ (by simp [h])]
  simp [Nat.min_eq_left h]

/-- `addConfig`'s shifting loop: the element at `j - 1` moved up one place. -/
theorem take_drop_shift {α : Type} (l : List α) (j : Nat) (h1 : 0 < j) (h2 : j ≤ l.length) :
    l.take j ++ l[j - 1] :: l.drop j = l.take (j - 1) ++ l[j - 1] :: l.drop (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [List.take_succ_eq_append_getElem (by omega), List.drop_eq_getElem_cons (i := k) (by omega)]
  simp only [List.append_assoc, List.singleton_append]

theorem getElem?_take_drop_pred {α : Type} (l : List α) (j : Nat) (x : α) (h1 : 0 < j)
    (h2 : j ≤ l.length) : (l.take j ++ x :: l.drop j)[j - 1]? = some l[j - 1] := by
  rw [List.getElem?_append_left (by simp; omega)]
  simp [show j - 1 < j by omega, List.getElem?_eq_getElem (show j - 1 < l.length by omega)]

/-- Where `addConfig`'s binary search ends: `g` goes at `lo`, every configuration before it below
`g`, the one at it above. -/
theorem insCfgL_eq_split (gs : List GCfg) (g : GCfg) (lo : Nat) (hlo : lo ≤ gs.length)
    (hbelow : ∀ i < lo, ∀ x, gs[i]? = some x → cmpCfgO x g = .lt)
    (habove : ∀ x, gs[lo]? = some x → cmpCfgO x g = .gt) :
    insCfgL gs g = gs.take lo ++ g :: gs.drop lo := by
  induction gs generalizing lo with
  | nil => simp [insCfgL]
  | cons a t ih =>
    cases lo with
    | zero =>
      have h := habove a rfl
      simp [insCfgL, h]
    | succ k =>
      have h := hbelow 0 (by omega) a rfl
      simp only [insCfgL, h, ↓reduceIte, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ih k (by simp at hlo; omega)
        (fun i hi x hx => hbelow (i + 1) (by omega) x (by simpa using hx))
        (fun x hx => habove x (by simpa using hx))]

theorem mem_foldl_addConfigL (l acc : List GCfg) (h : GCfg) :
    h ∈ l.foldl addConfigL acc ↔ h ∈ acc ∨ h ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons g l ih =>
    simp only [List.foldl_cons, ih, mem_addConfigL, List.mem_cons]
    exact or_assoc

end go

end etcd_txnlin
end EtcdGrove
end Perennial
