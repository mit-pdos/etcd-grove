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

A Go state represents a model state (`GOk gs S`): its configurations, closed under late effects,
are `S`'s up to the order of the pending writes (`setOf`); `Bounded n g` is what a configuration of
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

/-- `step(c, in, out)`: a failed write becomes pending (first), a failed read does nothing; else
the model's step, if `outEqual` accepts the output against the model's. -/
def stepL (g : GCfg) (x : InM) (y : OutM) : List GCfg :=
  if y.err then (if isWriteL x then [⟨g.st, x :: g.pend⟩] else [g])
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
def zIn : InM := ⟨W64 0, [], [], [], W64 0, ⟨W64 0, W64 0, W64 0, false⟩, [], [], [], []⟩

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

/-- The set a Go state represents. -/
def setOf (gs : List GCfg) : linkv.PSet GSt InM := fun c => ∃ g ∈ gs, CfgEquiv (absCfg g) c

/-- A Go state is closed under pending writes taking effect. -/
def GClosed (gs : List GCfg) : Prop :=
  ∀ g ∈ gs, ∀ c, linkv.PReach TS (absCfg g) c → ∃ g' ∈ gs, CfgEquiv (absCfg g') c

/-- The Go state `gs` represents `S`, and is closed. -/
def GOk (gs : List GCfg) (S : linkv.PSet GSt InM) : Prop := GClosed gs ∧ S = setOf gs

/-- What `closure(s)` returns of the configurations `gs` of `s`: configurations reached from
`gs`, and (up to equivalence) every configuration reached from `gs`. -/
def ClosureOk (gs out : List GCfg) : Prop :=
  (∀ g' ∈ out, ∃ g ∈ gs, linkv.PReach TS (absCfg g) (absCfg g')) ∧
  (∀ g ∈ gs, ∀ c, linkv.PReach TS (absCfg g) c → ∃ g' ∈ out, CfgEquiv (absCfg g') c)

/-- A store sorted strictly by key (what `find`'s binary search needs), of workload keys. -/
def GoodSt (st : GSt) : Prop := KeysSorted st.kvs ∧ ∀ e ∈ st.kvs, e.key' ∈ wksL

/-- The invariant of a configuration of a value made by `n` steps (see the file header). -/
def Bounded (n : Nat) (g : GCfg) : Prop :=
  GoodSt g.st ∧ (∀ p ∈ g.pend, WorkIn p) ∧ uint.nat g.st.rev + g.pend.length ≤ n

end go

end etcd_txnlin
end EtcdGrove
end Perennial
