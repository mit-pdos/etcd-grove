/- Lean-first (no Rocq counterpart).

# The cache workload's pending writes, with helping (cachelin step 2)

A cache-local copy of remote's pending-writes invariant (`Net/Proof/.../lib/remote/Pend.lean`) for the
cache workload (`examples/etcd/dist/client/watch.go`, `RunCache`): its writers' Puts go to the cluster's KV
through `remote.Do` (the store `kvR γk γc`, `kvremote/Store.lean`), its readers' Gets through the watch cache.
A cache read answers at a revision `r` (known by a prophecy) and linearizes when the KV reaches `r`, so the
commit of the write that makes revision `r` fires ("helps") the readers registered at `r`.

- **The invariant** `pendCtxH γkm γ` (at `pendHCtxN`): remote's `pendBody` with the store fixed to
  `kvR γkm.kv γkm.ch` and its state unfolded (the KV state `σ`, `etcdKV`, the change list's authority), with
  the facts `HOk` (lintest's state `run`s from the history, `PendOk` as remote's, `σ` good and of a log:
  `LogForm`), the plan `planOk` (every change is the put of an attempted Put input), and the reader registry
  (a mono list of `RRec`s at `γ.r`, each with its `readerEntry`).
- **A reader** (`RRec`: target `r`, input `x`, a status variable `d`, a collection token `t`) has its own
  invariant `readerInv` (at `readHN`) holding lintest's update for `x` (`linAU`) and a credit until it fires,
  then the fired output with the state `σr` it fired at and the continuation (or the token). Its entry in the
  registry holds, while the KV is below `r`, a credit, the reader's invariant and half its status (`none`);
  from `r` on, the status `some o`, persistently. Every reader still unfired has its target above the KV's
  revision (`readerEntry`), so it fires exactly when the KV's revision reaches its target.
- **The attempts**: slots `(c, j)` (`slotTok`, exclusive, from `slots_alloc`); `pendH_attempt` turns a slot's
  token into `slotUsed c j x` (exclusive) and the persistent `attempted γ x` (`slotsCtx`, at `slotsN`).
- **The write's step** is taken as a hypothesis, `PutStepPins`: the far side's state after a Put input's
  commit is the state before with the put's one change, and of a log (to be discharged from the store's
  `ChangesGen`, once the store is restricted to Put inputs and fixes its compaction: see
  `/shared/tmp/zeldovich-coordinator/cachelin/pendh-status.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Store
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWkKV
public import Perennial.Ghost.Token
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.GhostMap

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_txnlin
open go_etcd_io.etcd.server.v3.etcdserver

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- **A registered reader**: its target revision `r`, its input `x`, its status variable `d` and its
collection token `t`. -/
structure RRec where
  r : Nat
  x : VIn
  d : GName
  t : GName

instance RRec.countable : Pos.Countable RRec :=
  .ofInjective (fun e : RRec => Pos.Countable.encode (e.r, e.x, e.d, e.t))
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; rfl)

/-- **`σ` is its log's state**: nothing compacted, the empty base (`kvLogOkTo`'s first conjunct). -/
def LogForm (σ : KVState) : Prop := σ = kvStateOf σ.log σ.leases

theorem LogForm.compacted {σ : KVState} (h : LogForm σ) : σ.compacted = 0 := by
  unfold LogForm at h; rw [h]; rfl

theorem LogForm.rev {σ : KVState} (h : LogForm σ) : σ.rev = σ.changes.length := by
  simp only [KVState.rev, h.compacted, Nat.zero_add]

/-- **The far side's step of a Put input** (a hypothesis of the write lemmas; see the file header): from a
good state of a log, after the commit of the Put of `k ↦ v`, the far side's state (good, its changes
extending the ones before, abstracting to the model's step) is the state before with the put's one change,
and of a log. -/
def PutStepPins : Prop :=
  ∀ (σ σ' : KVState) (x : VIn) (k v : GoString), decIn x.1 = some (.put k v) →
    GoodKV σ → LogForm σ → ChangesGen σ → kvGood (linkv.absSt σ) →
    GoodKV σ' → ChangesGen σ' → σ.changes <+: σ'.changes →
    linkv.absSt σ' = (TSo.step (kvMi x) (linkv.absSt σ)).1 →
    σ'.changes = σ.changes ++ [[mvcc.Change.put k v (W64 0)]] ∧ LogForm σ'

/-- **What a fired reader learns**: the state `σr` it fired at has its target revision, is good and of a
log, and its output `o` is the store's answer there. -/
def FiredOk (e : RRec) (σr : KVState) (o : VOut) : Prop :=
  σr.rev = e.r ∧ LogForm σr ∧ GoodKV σr ∧ kvGood (linkv.absSt σr) ∧
    o = (TSo.step (kvMi e.x) (linkv.absSt σr)).2

/-- remote's pending-writes relation at the base store `TSo`. -/
abbrev PendOkH := github_com.mit_pdos.etcd_grove.examples.lib.remote.PendOk TSo

/-- A model input of a wire input that decodes to a Put. -/
theorem kvMi_put {x : VIn} {k v : GoString} (hx : decIn x.1 = some (.put k v)) : kvMi x = .put k v := by
  have h := kvMi_dec x
  rw [hx] at h
  exact (Option.some.inj h).symm

end pure

/-! ## Namespaces -/

section masks
variable [GooseExts]

def pendHN : Namespace := nroot.@"cachePend"
def pendHCtxN : Namespace := pendHN.@"ctx"
def readHN : Namespace := pendHN.@"read"
def slotsN : Namespace := nroot.@"cacheSlots"

/-- lintest's mask for the cache workload's updates: the server's and the pending writes'. -/
def EappH : CoPset := kvEop ∪ ↑pendHN

theorem pendHN_mask : (↑pendHN : CoPset) ⊆ ⊤ \ kvEop := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h => ?_⟩
  rw [kvEop, Std.LawfulSet.mem_union] at h
  rcases h with h | h
  · exact ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩
  · exact ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩

theorem pendHCtxN_sub : (↑pendHCtxN : CoPset) ⊆ ⊤ \ kvEop :=
  fun p hp => pendHN_mask p (nclose_subseteq pendHN "ctx" p hp)

theorem pendHCtxN_top : (↑pendHCtxN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The mask a write's commit runs at (the server's invariants and the pending writes' open) contains the
readers' invariants. -/
theorem readHN_sub : (↑readHN : CoPset) ⊆ (⊤ \ kvEop) \ ↑pendHCtxN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨pendHN_mask p (nclose_subseteq pendHN "read" p hp), fun h' =>
    (mask_ndot_ne' pendHN "read" "ctx" (by decide) p hp |> (Std.LawfulSet.mem_diff).1).2 h'⟩

/-- lintest's mask is inside a write's commit mask. -/
theorem eappH_sub : ⊤ \ EappH ⊆ (⊤ \ kvEop) \ ↑pendHCtxN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff] at hp ⊢
  rw [EappH, Std.LawfulSet.mem_union, not_or] at hp
  exact ⟨(Std.LawfulSet.mem_diff).2 ⟨hp.1, hp.2.1⟩,
    fun h => hp.2.2 (nclose_subseteq pendHN "ctx" p h)⟩

/-- ... and outside the readers' invariants. -/
theorem eappH_subR : ⊤ \ EappH ⊆ ((⊤ \ kvEop) \ ↑pendHCtxN) \ ↑readHN := by
  intro p hp
  have h1 := eappH_sub p hp
  rw [Std.LawfulSet.mem_diff] at hp ⊢
  rw [EappH, Std.LawfulSet.mem_union, not_or] at hp
  exact ⟨h1, fun h => hp.2.2 (nclose_subseteq pendHN "read" p h)⟩

theorem eappH_top : ⊤ \ EappH ⊆ ⊤ \ ↑pendHCtxN := by
  intro p hp
  have := eappH_sub p hp
  rw [Std.LawfulSet.mem_diff] at this ⊢
  exact ⟨CoPset.mem_full, this.2⟩

/-! ## The ghost state and the invariant -/

/-- The ghost names: remote's (lintest's state variable, the pending writes' map), the reader registry, the
slots' status and the attempts. -/
structure PendHNames where
  pn : PendNames
  r : GName
  t : GName
  a : GName

/-- The invariant's state (a record: `notes/decisions.md`, "Predicate indices"): lintest's history `h` and
model state `s`, the KV state `σ`, the pending writes `M` below `nx`, the registered readers `rs`. -/
structure HSt where
  h : List OpV
  s : linkv.PSet MS MI
  σ : KVState
  M : GMap Nat MI
  nx : Nat
  rs : List RRec

end masks

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- porcupine's model of the workload (txnlin's: `linkvtxnS`'s). -/
abbrev MH : SeqModel (linkv.PSet MS MI) OpV := linkv.pM TS decOp

/-- **What the program knows of a successful Put** of the wire input `x` answered `y`: `okFactK` (its
revision is the put of its key and value, in a state the client saw). -/
def putFact (γkm : client.KMNames) (x : Input) (y : Output) : IProp GF :=
  match decIn x with
  | some (.put k v) =>
    if y.Err' = false then etcd_partition.okFactK γkm ⟨y.Rev', k, v⟩ else iprop(True)
  | _ => iprop(True)

instance putFact_persistent (γkm : client.KMNames) (x : Input) (y : Output) :
    Persistent (putFact (GF := GF) γkm x y) := by
  unfold putFact
  split
  · split <;> infer_instance
  · infer_instance

include sem in
/-- **The cache workload's model** (`linkvtxnS`'s model and representation), whose `ioOk` also gives a
successful Put's `okFactK`. -/
def cacheS (γkm : client.KMNames) : ModelSpec GF (linkv.PSet MS MI) where
  M := MH
  rep := (linkvtxnS (GF := GF)).rep
  ioOk i o := iprop(∃ (x : Input) (y : Output), ⌜i = boxIn x ∧ o = boxOut y ∧ ValidIn x⌝ ∗
    putFact γkm x y)
  ioOk_pers _ _ := by infer_instance

/-- lintest's linearization point for the wire input `x` (remote's `linAU` at the cache's model and mask). -/
abbrev linAUH (γkm : client.KMNames) (γ : PendHNames) (x : VIn) (K : GoInterface → IProp GF) :
    IProp GF :=
  linAU (Gg := hG.goose_globalGS) (cacheS γkm) γ.pn EappH (boxIn x.1) K

/-- lintest's `libState` (remote's `pendLib` at the cache's model). -/
abbrev pendLibH (γkm : client.KMNames) (γ : PendHNames) (s : linkv.PSet MS MI) : IProp GF :=
  pendLib (Gg := hG.goose_globalGS) (cacheS γkm) γ.pn s

/-- **A reader's invariant's contents** (see the file header). -/
def readerBody (γkm : client.KMNames) (γ : PendHNames) (e : RRec) (K : GoInterface → IProp GF) :
    IProp GF :=
  iprop((linAUH γkm γ e.x K ∗ £ 1 ∗ dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option VOut)) ∨
    (∃ (o : VOut) (σr : KVState), dghostVar e.d DFrac.discard (some o) ∗
      monoListLbOwn γkm.ch σr.changes ∗ ⌜FiredOk e σr o⌝ ∗ (K (boxOut o.1) ∨ token e.t)))

/-- **A reader's invariant** (persistent). -/
def readerInv (γkm : client.KMNames) (γ : PendHNames) (e : RRec) (K : GoInterface → IProp GF) :
    IProp GF :=
  inv readHN (readerBody γkm γ e K)

instance readerInv_persistent γkm γ e K : Persistent (readerInv (GF := GF) γkm γ e K) := by
  unfold readerInv; infer_instance

/-- **A reader's entry in the registry** at the KV state `σ` (see the file header). -/
def readerEntry (γkm : client.KMNames) (γ : PendHNames) (σ : KVState) (e : RRec) : IProp GF :=
  if σ.rev < e.r then
    iprop(£ 1 ∗ (∃ K, readerInv γkm γ e K) ∗
      dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option VOut) ∗
      ⌜TSo.isWrite (kvMi e.x) = false⌝)
  else iprop(∃ o : VOut, dghostVar e.d DFrac.discard (some o))

/-- **The wire input `x` was attempted in the slot `(c, j)`** (persistent). -/
def attemptedAt (γ : PendHNames) (c j : Nat) (x : VIn) : IProp GF :=
  ghostMapElem (K := Nat × Nat) (V := VIn) γ.a (c, j) DFrac.discard x

/-- **The wire input `x` was attempted** (persistent). -/
def attempted (γ : PendHNames) (x : VIn) : IProp GF := iprop(∃ c j, attemptedAt γ c j x)

/-- **A Put of `k ↦ v` was attempted** (persistent). -/
def attemptedPut (γ : PendHNames) (k v : GoString) : IProp GF :=
  iprop(∃ x : VIn, ⌜decIn x.1 = some (.put k v)⌝ ∗ attempted γ x)

/-- **The slot `(c, j)`, unused** (exclusive). -/
def slotTok (γ : PendHNames) (c j : Nat) : IProp GF :=
  ghostMapElem (K := Nat × Nat) (V := Bool) γ.t (c, j) (DFrac.own 1) false

/-- **The slot `(c, j)`, used by the wire input `x`** (exclusive). -/
def slotUsed (γ : PendHNames) (c j : Nat) (x : VIn) : IProp GF :=
  iprop(ghostMapElem (K := Nat × Nat) (V := Bool) γ.t (c, j) (DFrac.own 1) true ∗ attemptedAt γ c j x)

/-- The slots' invariant's contents: the slots `L`, each unused or used, the attempts at the used ones. -/
def slotsBody (γ : PendHNames) (L : List (Nat × Nat)) : IProp GF :=
  iprop(∃ (T : GMap (Nat × Nat) Bool) (A : GMap (Nat × Nat) VIn), ghostMapAuth γ.t 1 T ∗
    ghostMapAuth γ.a 1 A ∗
    ⌜(∀ k, T !! k = some false → A !! k = none) ∧ (∀ k, A !! k ≠ none → T !! k = some true) ∧
      (∀ k, T !! k ≠ none → k ∈ L)⌝)

/-- **The slots' invariant** (persistent). -/
def slotsCtx (γ : PendHNames) (L : List (Nat × Nat)) : IProp GF := inv slotsN (slotsBody γ L)

instance slotsCtx_persistent γ L : Persistent (slotsCtx (GF := GF) γ L) := by
  unfold slotsCtx; infer_instance

/-- **The plan**: every change of `σ` is the put (lease `0`) of an attempted Put input (persistent). -/
def planOk (γ : PendHNames) (σ : KVState) : IProp GF :=
  iprop([∗list] cs ∈ σ.changes, [∗list] c ∈ cs,
    ∃ k v, ⌜c = mvcc.Change.put k v (W64 0)⌝ ∗ attemptedPut γ k v)

instance planOk_persistent γ σ : Persistent (planOk (GF := GF) γ σ) := by
  unfold planOk attemptedPut attempted attemptedAt; infer_instance

/-- **The invariant's facts** (see the file header). -/
def HOk (c : HSt) : Prop :=
  run MH MH.init c.h = some c.s ∧ PendOkH c.s (linkv.absSt c.σ) c.M c.nx ∧
    GoodKV c.σ ∧ kvGood (linkv.absSt c.σ) ∧ ChangesGen c.σ ∧ LogForm c.σ ∧ 1 ≤ c.σ.rev

/-- **The invariant's contents** (see the file header). -/
def pendBodyH (γkm : client.KMNames) (γ : PendHNames) : IProp GF :=
  iprop(∃ c : HSt, ghostVar γ.pn.s (1 : Qp).half c.h ∗ etcdKV γkm.kv c.σ ∗
    monoListAuthOwn γkm.ch 1 c.σ.changes ∗ ghostMapAuth γ.pn.p 1 c.M ∗ monoListAuthOwn γ.r 1 c.rs ∗
    ⌜HOk c⌝ ∗ planOk γ c.σ ∗ [∗list] e ∈ c.rs, readerEntry γkm γ c.σ e)

/-- **The invariant** (persistent). -/
def pendCtxH (γkm : client.KMNames) (γ : PendHNames) : IProp GF := inv pendHCtxN (pendBodyH γkm γ)

instance pendCtxH_persistent γkm γ : Persistent (pendCtxH (GF := GF) γkm γ) := by
  unfold pendCtxH; infer_instance

/-- **A registered reader's handle**: its place `n` in the registry, its invariant, its collection token. -/
def readerTok (γkm : client.KMNames) (γ : PendHNames) (n : Nat) (e : RRec)
    (K : GoInterface → IProp GF) : IProp GF :=
  iprop(monoListIdxOwn γ.r n e ∗ readerInv γkm γ e K ∗ token e.t)

end defs

/-! ## Laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **lintest's update committed** at a step of the model from the state its history reaches (remote's
`pend_commit_core`, without the store): the history extended, and lintest's continuation. -/
theorem commitH_core (γkm : client.KMNames) (γ : PendHNames) (x : VIn) (o : GoInterface)
    (K : GoInterface → IProp GF) (E : CoPset) (hsub : ⊤ \ EappH ⊆ E) (h : List OpV)
    (s0 s1 : linkv.PSet MS MI) (Hr : run MH MH.init h = some s0)
    (Hst : MH.step s0 (boxIn x.1, o) = some s1) :
    ⊢ linAUH γkm γ x K -∗ ghostVar γ.pn.s (1 : Qp).half h -∗
      |={E, ∅}=> ghostVar γ.pn.s (1 : Qp).half (h ++ [(boxIn x.1, o)]) ∗
        ⌜run MH MH.init (h ++ [(boxIn x.1, o)]) = some s1⌝ ∗ |={∅, E}=> K o := by
  iintro HU Hv
  imod (fupd_mask_subseteq hsub) with Hclose3
  unfold linAUH linAU
  imod HU with ⟨%s, Hl, HU⟩
  unfold pendLib
  icases Hl with ⟨%h0, Hl, %Hr0⟩
  ihave %Heq := ghostVar_agree γ.pn.s h (1 : Qp).half h0 (1 : Qp).half $$ Hv Hl
  subst Heq
  have Hs0 : s = s0 := Option.some.inj (Hr0.symm.trans Hr)
  subst Hs0
  have Hr' := run_snoc MH MH.init h s s1 _ Hr Hst
  imod ghostVar_update_halves (h ++ [(boxIn x.1, o)]) γ.pn.s h h $$ Hv Hl with ⟨Hv, Hl⟩
  imodintro
  iframe Hv
  isplitr
  · ipureintro; exact Hr'
  imod HU $$ %s1 %o [Hl] with HK
  · isplitl [Hl]
    · iexists _
      iframe Hl
      ipureintro; exact Hr'
    · ipureintro; exact Hst
  imod Hclose3 with -
  imodintro
  iexact HK

include hG sem package_sem in
/-- **A read's step** at a good state: the model steps with the store's answer, the state unchanged. -/
theorem readStep (γk : KVNames) (γc : GName) (x : VIn) (hrd : TSo.isWrite (kvMi x) = false)
    {s : linkv.PSet MS MI} {st : MS} {M : GMap Nat MI} {nx : Nat} (H : PendOkH s st M nx)
    (hg : kvGood st) :
    ∃ s', MH.step s (boxIn x.1, boxOut (TSo.step (kvMi x) st).2.1) = some s' ∧
      PendOkH s' st M nx := by
  obtain ⟨s', h1, h2⟩ := (kvPendDec (GF := GF) γk γc).pendOk_ok H hg x
  have hst : (TSo.step (kvMi x) st).1 = st := linkv.mStep_read wks (kvMi x) st hrd
  refine ⟨s', h1, ?_⟩
  have h2' : PendOkH s' (TSo.step (kvMi x) st).1 M nx := h2
  rw [hst] at h2'
  exact h2'

/-- **One reader fired** at its target, the KV's new revision (see the file header). -/
theorem fireOne (γkm : client.KMNames) (γ : PendHNames) (E : CoPset) (hR : ↑readHN ⊆ E)
    (hsub : ⊤ \ EappH ⊆ E \ ↑readHN) (σ σ' : KVState) (e : RRec) (he : σ.rev < e.r)
    (he' : e.r = σ'.rev) (hσ' : LogForm σ' ∧ GoodKV σ' ∧ kvGood (linkv.absSt σ'))
    (h : List OpV) (s : linkv.PSet MS MI) (M : GMap Nat MI) (nx : Nat)
    (Hok : run MH MH.init h = some s ∧ PendOkH s (linkv.absSt σ') M nx) :
    ▷ readerEntry γkm γ σ e ∗ ghostVar γ.pn.s (1 : Qp).half h ∗ monoListLbOwn γkm.ch σ'.changes ⊢
      |={E}=> ▷ readerEntry γkm γ σ' e ∗ ∃ h' s', ghostVar γ.pn.s (1 : Qp).half h' ∗
        ⌜run MH MH.init h' = some s' ∧ PendOkH s' (linkv.absSt σ') M nx⌝ := by
  have he2 : ¬ σ'.rev < e.r := by omega
  simp only [readerEntry, he, he2, ↓reduceIte]
  iintro ⟨He, Hv, #Hlb⟩
  icases He with ⟨>Hlc, HI, >Hd, >%hrd⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ HI with ⟨%K, HI⟩
  imod (lc_fupd_elim_later (E := E) (P := readerInv γkm γ e K)) $$ Hlc HI with #HI
  unfold readerInv
  iinv HI with Hc Hclose
  try (exact hR)
  iunfold readerBody at Hc
  icases Hc with (⟨HU, >Hlc, >Hd'⟩ | Hc)
  · imod (lc_fupd_elim_later (E := E \ ↑readHN) (P := linAUH γkm γ e.x K)) $$ Hlc HU with HU
    obtain ⟨s', Hst, Hok'⟩ := readStep (GF := GF) γkm.kv γkm.ch e.x hrd Hok.2 hσ'.2.2
    imod commitH_core γkm γ e.x _ K (E \ ↑readHN) hsub h s s' Hok.1 Hst $$ HU Hv
      with ⟨Hv, %Hr', HK⟩
    imod HK with HK
    imod dghostVar_update_halves (some (TSo.step (kvMi e.x) (linkv.absSt σ')).2) e.d
      (none : Option VOut) (none : Option VOut) $$ Hd Hd' with ⟨Hd, -⟩
    imod dghostVar_persist e.d (1 : Qp).half (some (TSo.step (kvMi e.x) (linkv.absSt σ')).2) $$ Hd
      with #Hd
    imod Hclose $$ [HK] with -
    · inext
      iunfold readerBody
      iright
      iexists (TSo.step (kvMi e.x) (linkv.absSt σ')).2, σ'
      iframe Hd Hlb
      isplitr
      · ipureintro; exact ⟨he'.symm, hσ'.1, hσ'.2.1, hσ'.2.2, rfl⟩
      ileft; iexact HK
    imodintro
    isplitl []
    · inext
      iexists (TSo.step (kvMi e.x) (linkv.absSt σ')).2
      iexact Hd
    iexists _, s'
    iframe Hv
    ipureintro; exact ⟨Hr', Hok'⟩
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%σr, Hc⟩
    icases Hc with ⟨>#Hd', -⟩
    icases dghostVar_agree e.d (none : Option VOut) (DFrac.own (1 : Qp).half) (some o')
      DFrac.discard $$ Hd Hd' with %hc
    cases hc

/-- An entry that does not fire is the same at the new state. -/
theorem keepOne (γkm : client.KMNames) (γ : PendHNames) (σ σ' : KVState) (e : RRec)
    (hrev : σ'.rev = σ.rev + 1) (hn : ¬ (σ.rev < e.r ∧ e.r = σ'.rev)) :
    readerEntry (GF := GF) γkm γ σ e ⊢ readerEntry γkm γ σ' e := by
  by_cases h : σ.rev < e.r
  · have h' : σ'.rev < e.r := by omega
    simp only [readerEntry, h, h', ↓reduceIte]
    exact .rfl
  · have h' : ¬ σ'.rev < e.r := by omega
    simp only [readerEntry, h, h', ↓reduceIte]
    exact .rfl

/-- **Every reader whose target is the KV's new revision fired** (`fireOne`, `keepOne`). -/
theorem fireAll (γkm : client.KMNames) (γ : PendHNames) (E : CoPset) (hR : ↑readHN ⊆ E)
    (hsub : ⊤ \ EappH ⊆ E \ ↑readHN) (σ σ' : KVState) (hrev : σ'.rev = σ.rev + 1)
    (hσ' : LogForm σ' ∧ GoodKV σ' ∧ kvGood (linkv.absSt σ')) (M : GMap Nat MI) (nx : Nat) :
    ∀ (rs : List RRec) (h : List OpV) (s : linkv.PSet MS MI),
      (run MH MH.init h = some s ∧ PendOkH s (linkv.absSt σ') M nx) →
      ([∗list] e ∈ rs, ▷ readerEntry γkm γ σ e) ∗ ghostVar γ.pn.s (1 : Qp).half h ∗
        monoListLbOwn γkm.ch σ'.changes ⊢
      |={E}=> ([∗list] e ∈ rs, ▷ readerEntry γkm γ σ' e) ∗ ∃ h' s',
        ghostVar γ.pn.s (1 : Qp).half h' ∗
        ⌜run MH MH.init h' = some s' ∧ PendOkH s' (linkv.absSt σ') M nx⌝
  | [], h, s, Hok => by
    iintro ⟨-, Hv, -⟩
    imodintro
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iexists h, s
    iframe Hv
    ipureintro; exact Hok
  | e :: rs, h, s, Hok => by
    iintro ⟨Hl, Hv, #Hlb⟩
    ihave ⟨He, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    by_cases hf : σ.rev < e.r ∧ e.r = σ'.rev
    · imod fireOne γkm γ E hR hsub σ σ' e hf.1 hf.2 hσ' h s M nx Hok $$ [He Hv]
        with ⟨He, %h1, %s1, Hv, %Hok1⟩
      · iframe He Hv Hlb
      imod fireAll γkm γ E hR hsub σ σ' hrev hσ' M nx rs h1 s1 Hok1 $$ [Hl Hv]
        with ⟨Hl, Hr⟩
      · iframe Hl Hv Hlb
      imodintro
      iframe Hr
      iapply BigSepL.bigSepL_cons.2
      iframe He Hl
    · imod fireAll γkm γ E hR hsub σ σ' hrev hσ' M nx rs h s Hok $$ [Hl Hv]
        with ⟨Hl, Hr⟩
      · iframe Hl Hv Hlb
      imodintro
      iframe Hr
      iapply BigSepL.bigSepL_cons.2
      iframe Hl
      inext
      iapply keepOne γkm γ σ σ' e hrev hf $$ He

end laws

end etcd_dist_client
end EtcdGrove
end Perennial
