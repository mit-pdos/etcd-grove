/-
The shared state the naming workload's calls run in (`nmEnv`), and what its writer owns between them (`nmLists`: the
`List`s so far; `nmRound`: the updates sent, by round).
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section pure
variable [GooseExts]

/-- The round an update belongs to; `last` is after every round. -/
def NmId.round : NmId → Nat
  | .add i => i.val
  | .repl i => i.val
  | .del i => i.val
  | .last => 20

/-- The updates sent before the round `i`. -/
def nmBefore (ops : List (NmId × Bool)) (i : Nat) : Prop := ∀ o ∈ ops, o.1.round < i

/-- A request's updates: more than one, or one registration, or one removal. -/
theorem NmId.upMs_cases (d : NmId) : d.upMs.length ≠ 1 ∨ (∃ k a, d.upMs = [⟨W8 0, k, a, []⟩]) ∨
    ∃ k, d.upMs = [⟨W8 1, k, [], []⟩] := by
  cases d with
  | add i => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  | repl i => left; simp [NmId.upMs, NmId.dels, NmId.adds]
  | del i => exact Or.inr (Or.inr ⟨_, rfl⟩)
  | last => exact Or.inr (Or.inl ⟨_, _, rfl⟩)

theorem nmBefore.fresh {ops : List (NmId × Bool)} {i : Nat} (h : nmBefore ops i) {d : NmId} (hd : i ≤ d.round) :
    d ∉ ops.map Prod.fst := by
  intro hm
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
  have := h o ho
  omega

theorem nmSizeOk : epSizeOk go!"nm/svc" := by
  refine Nat.le_trans (m := 100) ?_ (by decide)
  decide +kernel

theorem nmBefore.mono {ops : List (NmId × Bool)} {i j : Nat} (h : nmBefore ops i) (hij : i ≤ j) : nmBefore ops j :=
  fun o ho => Nat.lt_of_lt_of_le (h o ho) hij

theorem nmBefore.snoc {ops : List (NmId × Bool)} {i : Nat} (h : nmBefore ops i) {o : NmId × Bool}
    (ho : o.1.round < i) : nmBefore (ops ++ [o]) i := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton] at hx; subst hx; exact ho

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The workload's shared state** (persistent): the prefix `nm/svc/` of the KV `γk`, whose changes are the
workload's alone, its history the log of `N`. -/
def nmEnv (N : NmNames) (γr : ServerRaftNames) (γk : KVNames) : IProp GF :=
  iprop(∃ (γ γh : GName) (σ₀ : KVState), ⌜nmStart σ₀⌝ ∗ kvInv γr γk ∗ kvPfxHV γk nmDir γ nmChOk γh σ₀ ∗ nmInv N γ ∗
    monoListLbOwn γh ([] : List (List mvcc.Change)))

instance nmEnv_persistent (N : NmNames) (γr : ServerRaftNames) (γk : KVNames) :
    Persistent (nmEnv (GF := GF) N γr γk) := by
  unfold nmEnv; infer_instance

/-- **What the `List`s returned** (a `[]Key2EndpointMap`, owned): each the endpoints of a state of the past,
before the last update. -/
def nmLists (sl : GoSlice) (γk : KVNames) : IProp GF :=
  iprop(∃ (ms : List Loc) (σs : List KVState), sl ↦* ms ∗ ownSliceCap Loc sl (DFrac.own 1) ∗
    [∗list] m;σ ∈ ms;σs, kvPast γk σ ∗
      ⌜nmAddUp .last ∉ (nmUps nmDir σ).flatten⌝ ∗ m ↦$ epMap (epKvs go!"nm/svc" σ.kvs))

/-- **The updates sent** (a `[]namingOp`, owned), and the workload's record of them. -/
def nmOps (sl : GoSlice) (N : NmNames) (ops : List (NmId × Bool)) : IProp GF :=
  iprop(∃ vs : List client.namingOp, sl ↦* vs ∗ ownSliceCap client.namingOp sl (DFrac.own 1) ∗
    □ ([∗list] v;o ∈ vs;ops, upsAt v.ups' o.1.upMs ∗ ⌜v.ok' = o.2⌝) ∗ nmSent N ops)

theorem upsAt_one (sl : GoSlice) (p : Loc) (u : UpM) :
    ⊢ sl ↦*□ [p] -∗ isUp (GF := GF) p u -∗ upsAt sl [u] := by
  iintro #Hs #Hp
  iunfold upsAt
  iexists [p]
  iframe Hs
  iapply BigSepL2.bigSepL2_singleton.2
  iexact Hp

theorem upsAt_two (sl : GoSlice) (p q : Loc) (u v : UpM) :
    ⊢ sl ↦*□ [p, q] -∗ isUp (GF := GF) p u -∗ isUp q v -∗ upsAt sl [u, v] := by
  iintro #Hs #Hp #Hq
  iunfold upsAt
  iexists [p, q]
  iframe Hs
  iapply BigSepL2.bigSepL2_cons.2
  iframe Hp
  iapply BigSepL2.bigSepL2_singleton.2
  iexact Hq

theorem nmOps_nil (N : NmNames) : ⊢ nmSent N [] ={⊤}=∗ nmOps (GF := GF) slice.nil N [] := by
  iintro H
  imodintro
  iunfold nmOps
  iexists []
  iframe H
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  iintro !>
  iapply BigSepL2.bigSepL2_nil.2
  itrivial

theorem nmLists_nil (γk : KVNames) : ⊢ nmLists (GF := GF) slice.nil γk := by
  iunfold nmLists
  iexists [], []
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  iapply BigSepL2.bigSepL2_nil.2
  itrivial

theorem nmSent_out (N : NmNames) (d : NmId) (ops : List (NmId × Bool)) (e : GoInterface) :
    ⊢ (∀ ok : Bool, (if ok then nmDone (GF := GF) N d else iprop(True)) -∗ nmSent N (ops ++ [(d, ok)])) -∗
      upsOut (nmTxn d) (fun _ => nmDone N d) e -∗ nmSent N (ops ++ [(d, decide (e = GoInterface.nil))]) := by
  iintro H Hout
  iunfold upsOut at Hout
  icases Hout with (⟨%he, %σ, #Hd, -⟩ | ⟨%he, -⟩)
  · rw [decide_eq_true he]
    iapply H
    simp only [↓reduceIte]
    iexact Hd
  · rw [decide_eq_false he]
    iapply H
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
