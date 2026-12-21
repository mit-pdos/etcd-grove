/-
Lean-first (no Rocq counterpart).

# txnwork: the library's abstract state over etcd's KV (over the extended model, kvscw-tw18)

What `Apply`'s spec (`Spec/.../txnwork/Apply.lean`) is stated with: lintest's `libState` for the family
`txnFam` (`TxnFam.lean`), whose states are sets of the model's configurations (`linkv.PSet GSt InM`), and
the instance's invariant with the server's KV state.

## The state

Under lintest's commit-then-answer `decApplySpec` (2026-12-06, (A)) a library commits a state `S'` that the
answer, chosen later, steps to a superset of (`txnFam.le`: inclusion). `Apply` commits only states of
one form: the configurations reachable from one configuration `c₀` by pending writes taking effect
(`reach c₀`; the initial state `pInit TS` is `reach ⟨gSt0, []⟩`, `reach_init`). So the library state
`linkvState γ S` is half of a ghost variable at `γ.h` holding `c₀` (a configuration is countable; a set
of them is not) with `S = reach c₀`. The other half is in the instance's invariant `linkvInv γ γk` (at
`linkvInvN`), with the server's `etcdKV γk σ`, the authority of the **pending writes** `M` (a ghost map,
`γ.p`, of model inputs: the failed writes committed as pending, whose update the server has not yet
fired) and the **revisions' states** (`revOwn`: every revision the state had to the state, a ghost map
at `γ.r`, which a read's commit uses to find the state its answer was read at). `LinkvOk c₀ σ M nx`
relates them: the real configuration (`gstOf σ`, with exactly `M`'s writes pending) is reachable from
`c₀`, the store is of workload keys (`GoodSt`), the pending writes are inputs `Gen` may return, and the
keys of `M` are below `nx`.

`linkvInv_alloc`: the invariant and `linkvState γ (linkv.pInit TS)`, from `etcdKV` at a state whose
store is the model's initial one (`gstOf σ = gSt0`).

(Until 2026-12-06 this file was over the old model, `linkv.PSet MS MI`, `decIn`, `outAt`, with the steps
`Apply`'s proof took at its commits: `write_ok_au`, `write_pend_au`, `write_err_commit`,
`read_err_commit`, `read_ok_au`, `callInv`. Their counterparts over the extended model are
`ApplySteps.lean`'s, kvscw-tw19.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnFam
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Refine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Enc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

/-! ## The configurations are countable (the library state's ghost variable) -/

section countable
variable [GooseExts]

instance entry_countable : Pos.Countable entry :=
  .ofInjective (fun r => Pos.Countable.encode (r.key', r.r'))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance gst_countable : Pos.Countable GSt :=
  .ofInjective (fun r => Pos.Countable.encode (r.kvs, r.rev))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance mc_countable : Pos.Countable MC :=
  .ofInjective (fun r => Pos.Countable.encode (r.st, r.pend))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

end countable

instance KVState.inhabited : Inhabited KVState := ⟨{ compacted := 0, base := ∅, changes := [] }⟩

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- **The configurations reachable from `c₀`** by pending writes taking effect (see the file header). -/
def reach (c₀ : MC) : linkv.PSet GSt InM := fun c => linkv.PReach TS c₀ c

/-- The initial state is the configurations reachable from the initial configuration. -/
theorem reach_init : reach ⟨gSt0, []⟩ = linkv.pInit TS := by
  funext c
  apply propext
  constructor
  · intro h
    have hc : ∀ c₁ c₂ : MC, linkv.PReach TS c₁ c₂ → c₁ = ⟨gSt0, []⟩ → c₂ = ⟨gSt0, []⟩ := by
      intro c₁ c₂ hr
      induction hr with
      | refl => exact id
      | step hs _ ih =>
        intro he
        apply ih
        subst he
        cases hs with
        | apply i hi => cases hi
        | perm p hp => rw [List.Perm.nil_eq hp.symm]
    exact hc _ _ h rfl
  · intro h
    show linkv.PReach TS _ c
    rw [show c = ⟨gSt0, []⟩ from h]
    exact .refl _

/-- The pending writes (in some order). -/
def pendIns (M : GMap Nat InM) : List InM := M.toList.map Prod.snd

theorem pendIns_insert (M : GMap Nat InM) (n : Nat) (i : InM) (h : M !! n = none) :
    (pendIns (GMap.insert n i M)).Perm (i :: pendIns M) := by
  unfold pendIns
  have hp := Iris.Std.LawfulFiniteMap.toList_insert (M := GMap Nat) (m := M) (k := n) (v := i) h
  exact hp.map Prod.snd

theorem pendIns_delete (M : GMap Nat InM) (n : Nat) (i : InM) (h : M !! n = some i) :
    (pendIns M).Perm (i :: pendIns (GMap.delete n M)) := by
  unfold pendIns
  have hp := Iris.Std.LawfulFiniteMap.toList_delete (M := GMap Nat) (m := M) (k := n) (v := i) h
  exact hp.map Prod.snd

/-- **The invariant's relation** (see the file header). -/
structure LinkvOk (c₀ : MC) (σ : KVState) (M : GMap Nat InM) (nx : Nat) : Prop where
  good : GoodSt (gstOf σ)
  fresh : ∀ n, nx ≤ n → M !! n = none
  gen : ∀ n i, M !! n = some i → GenIn i
  cfg : linkv.PReach TS c₀ ⟨gstOf σ, pendIns M⟩
  /-- invariant `lease-zero` (SCW 11): no lease is granted (the workload grants none, and is the KV's only
  writer) and every key-value has lease `0` (`leaseZ`): what a lease comparison's verdict reads. -/
  lz : σ.leases = [] ∧ leaseZ σ.kvs

/-- The relation at the start: the model's initial configuration, nothing pending. -/
theorem linkvOk_init (σ : KVState) (he : gstOf σ = gSt0) (hl : σ.leases = []) :
    LinkvOk ⟨gSt0, []⟩ σ (∅ : GMap Nat InM) 0 := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ h => ?_, ?_, hl, ?_⟩
  · rw [he]; exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  · exact absurd h (by simp)
  · rw [he]
    have : pendIns (∅ : GMap Nat InM) = [] := by simp [pendIns]
    rw [this]
    exact .refl _
  · exact leaseZ_of_gst0 σ he

end pure

/-! ## The ghost state and the invariant -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- The instance's ghost names: the library state's variable, the pending writes' map, the revisions'
states' map. -/
structure LinkvNames where
  h : GName
  p : GName
  r : GName

/-- The instance's namespace: its invariant's (`linkvInvN`) and a read's call's (`callN`). -/
def linkvN : Namespace := nroot .@ "linkvtxn"

/-- The instance's invariant's namespace. -/
def linkvInvN : Namespace := linkvN .@ "inv"

/-- A read's call invariant's namespace (`callInv`). -/
def callN : Namespace := linkvN .@ "call"

/-- **`Apply`'s mask** (`applySpec`'s `Eapp`): the server's invariants open where it fires a
client's update (`kvAu1`'s outer mask leaves them out), and the instance's. -/
def linkvE : CoPset := ↑srvRaftN ∪ ↑kvN ∪ ↑linkvN

theorem linkvN_mask : (↑linkvN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN :=
  Perennial.mask_ndot_ne2 nroot _ _ _ (by decide) (by decide)

theorem linkvInvN_mask : (↑linkvInvN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN :=
  nclose_subseteq' _ linkvN_mask

theorem callN_mask : (↑callN : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨linkvN_mask p (nclose_subseteq _ _ p hp),
    fun h' => ndot_ne_disjoint linkvN (by decide : "call" ≠ "inv") p ⟨hp, h'⟩⟩

theorem linkvE_mask' : ⊤ \ linkvE ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff] at hp
  obtain ⟨-, hn⟩ := hp
  unfold linkvE at hn
  simp only [Iris.Std.LawfulSet.mem_union, not_or] at hn
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨⟨CoPset.mem_full, hn.1.1⟩, hn.1.2⟩, hn.2⟩

theorem linkvE_mask : ⊤ \ linkvE ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN := by
  intro p hp
  have := linkvE_mask' p hp
  rw [Iris.Std.LawfulSet.mem_diff] at this ⊢
  exact ⟨this.1, fun h' => this.2 (nclose_subseteq _ _ p h')⟩

theorem linkvE_mask_call :
    ⊤ \ linkvE ⊆ (((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN) \ ↑callN := by
  intro p hp
  have := linkvE_mask' p hp
  rw [Iris.Std.LawfulSet.mem_diff] at this
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨linkvE_mask p hp, fun h' => this.2 (nclose_subseteq _ _ p h')⟩

theorem linkvE_mask_top : ⊤ \ linkvE ⊆ ⊤ \ ↑linkvInvN := by
  intro p hp
  have := linkvE_mask p hp
  rw [Iris.Std.LawfulSet.mem_diff] at this ⊢
  exact ⟨CoPset.mem_full, this.2⟩

/-- **The library's abstract state** (`lintest`'s `libState`; see the file header). -/
def linkvState (γ : LinkvNames) (S : linkv.PSet GSt InM) : IProp GF :=
  iprop(∃ c₀ : MC, ghostVar γ.h (1 : Qp).half c₀ ∗ ⌜S = reach c₀⌝)

/-- **A pending write's token** (exclusive): the write `i` committed as pending under `n`. -/
def pendTok (γ : LinkvNames) (n : Nat) (i : InM) : IProp GF :=
  ghostMapElem γ.p n (DFrac.own 1) i

/-- The revisions' map at the state `σ`: its revision holds it, no later one is there. -/
def RevOk (Mr : GMap Nat KVState) (σ : KVState) : Prop :=
  Mr !! σ.rev = some σ ∧ ∀ n, σ.rev < n → Mr !! n = none

/-- **The revisions' states** (see the file header), with the current one's element, read-only. -/
def revOwn (γ : LinkvNames) (σ : KVState) : IProp GF :=
  iprop(∃ Mr : GMap Nat KVState, ghostMapAuth γ.r 1 Mr ∗
    ghostMapElem γ.r σ.rev DFrac.discard σ ∗ ⌜RevOk Mr σ⌝)

instance revOwn_timeless (γ : LinkvNames) (σ : KVState) : Timeless (revOwn (GF := GF) γ σ) := by
  unfold revOwn; infer_instance

/-- The invariant's contents (see the file header). -/
def linkvInvBody (γ : LinkvNames) (γk : KVNames) : IProp GF :=
  iprop(∃ (c₀ : MC) (σ : KVState) (M : GMap Nat InM) (nx : Nat),
    ghostVar γ.h (1 : Qp).half c₀ ∗ etcdKV γk σ ∗ ghostMapAuth γ.p 1 M ∗ revOwn γ σ ∗
    ⌜LinkvOk c₀ σ M nx⌝)

instance linkvInvBody_timeless (γ : LinkvNames) (γk : KVNames) :
    Timeless (linkvInvBody (GF := GF) γ γk) := by
  unfold linkvInvBody; infer_instance

/-- **The instance's invariant** (see the file header). -/
def linkvInv (γ : LinkvNames) (γk : KVNames) : IProp GF :=
  iprop(inv linkvInvN (linkvInvBody γ γk))

instance linkvInv_persistent (γ : LinkvNames) (γk : KVNames) :
    Persistent (linkvInv (GF := GF) γ γk) := by
  unfold linkvInv; infer_instance

end defs

/-! ## The ghost steps -/

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- The revisions' map, after a step: the next revision's state added, if it moved. -/
theorem revOwn_step (γ : LinkvNames) (op : KVOp) (σ : KVState) (hop : op.isKV) :
    revOwn (GF := GF) γ σ ⊢ |==> revOwn γ (kvOpStep op σ) := by
  iintro H
  rcases kvOpStep_cases op σ hop with he | hr
  · rw [he]; imodintro; iexact H
  iunfold revOwn at H
  icases H with ⟨%Mr, HA, -, %Hok⟩
  have hfresh : Mr !! (σ.rev + 1) = none := Hok.2 _ (by omega)
  imod ghost_map_insert_persist (σ.rev + 1) (kvOpStep op σ) hfresh $$ HA with ⟨HA, #He⟩
  imodintro
  iunfold revOwn
  iexists _
  rw [hr]
  iframe He HA
  ipureintro
  refine ⟨?_, fun n hn => ?_⟩
  · rw [hr]; exact GMap.lookup_insert _ _ _
  · rw [GMap.lookup_insert_ne _ _ (by omega)]
    exact Hok.2 n (by omega)

/-- The current revision's state, read-only. -/
theorem revOwn_elem (γ : LinkvNames) (σ : KVState) :
    revOwn (GF := GF) γ σ ⊢ revOwn γ σ ∗ ghostMapElem γ.r σ.rev DFrac.discard σ := by
  iintro H
  iunfold revOwn at H
  icases H with ⟨%Mr, HA, #He, %Hok⟩
  iframe He
  iunfold revOwn
  iexists Mr
  iframe He HA
  ipureintro; exact Hok

/-- **The invariant, allocated** from `etcdKV` at a state whose store is the model's initial one;
with the library's initial state. -/
theorem linkvInv_alloc (γk : KVNames) (σ : KVState) (he : gstOf σ = gSt0) (hl : σ.leases = [])
    (Em : CoPset) :
    etcdKV (GF := GF) γk σ ⊢ |={Em}=> ∃ γ : LinkvNames, linkvInv γ γk ∗
      linkvState γ (linkv.pInit TS) := by
  iintro Hσ
  imod ghostVar_alloc (GF := GF) (⟨gSt0, []⟩ : MC) with ⟨%γh, Hh⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := InM) with ⟨%γp, Hp⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := KVState) with ⟨%γr, Hr⟩
  imod ghost_map_insert_persist σ.rev σ rfl $$ Hr with ⟨Hr, #He⟩
  icases (ghostVar_split_half γh 1 (⟨gSt0, []⟩ : MC)).1 $$ Hh with ⟨Hh1, Hh2⟩
  imod inv_alloc linkvInvN Em (linkvInvBody (GF := GF) ⟨γh, γp, γr⟩ γk) $$ [Hh1 Hσ Hp Hr]
    with #Hinv
  · inext
    iunfold linkvInvBody
    iexists ⟨gSt0, []⟩, σ, ∅, 0
    iframe
    isplitl
    · iunfold revOwn
      iexists _
      iframe He Hr
      ipureintro
      exact ⟨GMap.lookup_insert _ _ _, fun n hn => by
        rw [GMap.lookup_insert_ne _ _ (by omega)]; rfl⟩
    ipureintro; exact linkvOk_init σ he hl
  imodintro
  iexists ⟨γh, γp, γr⟩
  iunfold linkvInv
  iframe Hinv
  iunfold linkvState
  iexists ⟨gSt0, []⟩
  iframe
  ipureintro; exact reach_init.symm

end proofs

end etcd_txnlin
end EtcdGrove
end Perennial
