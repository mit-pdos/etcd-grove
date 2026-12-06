/- Lean-first (no Rocq counterpart).

# The cache workload's pending writes, with helping (cachelin step 2)

A cache-local copy of remote's pending-writes invariant (`Net/Proof/.../lib/remote/Pend.lean`) for the
cache workload (`examples/etcd/dist/client/watch.go`, `RunCache`). Its writers' Puts go to the cluster's KV
through `remote.Do`, at the store of Put inputs `kvR isPut γk γc` (`kvremote/Store.lean`). Its readers' Gets
go through the watch cache. A cache read answers at a revision `r` (known by a prophecy) and linearizes
when the KV reaches `r`, so the commit of the write that makes revision `r` fires ("helps") the readers
registered at `r`.

- **The invariant** `pendCtxH γkm γ` (at `pendHCtxN`) is remote's `pendBody` with the store fixed to
  `kvR isPut γkm.kv γkm.ch` and its state unfolded: the KV state `σ`, `etcdKV`, the change list's
  authority. With it come the facts `HOk` (lintest's state `run`s from the history, `PendOk` as remote's, the
  store's facts of `σ`), the plan `planOk` (every change is the put of an attempted Put input), and the
  reader registry (a mono list of `RRec`s at `γ.r`, each with its `readerEntry`).
- **A reader** (`RRec`: target `r`, input `x`, a status variable `d`, a collection token `t`) has its own
  invariant `readerInv` (at `readHN`). Until the reader fires, it holds lintest's update for `x` (`linAU`) and
  a credit; after, the fired output, the state `σr` it fired at, and the continuation (or the token). The
  reader's entry in the registry depends on the KV's revision. Below `r`, it holds a credit, the reader's
  invariant and half the status (`none`). From `r` on, it holds the status `some o`, persistently. So every
  reader still unfired has its target above the KV's revision, and fires exactly when the KV's revision
  reaches its target (`fireAll`, at each write's commit).
- **The write's step**: the far side's state after a Put's commit is the state before with the put's one
  change (`putPins`, from the store's `ChangesGen isPut`, its pinned compaction and base, and the model's
  step); after an abort, the state's changes are unchanged (`abortPins`).
- **The attempts**: slots `(c, j)` (`slotTok`, exclusive, from `pendH_alloc`). `pendH_attempt` turns a
  slot's token into `slotUsed c j x` (exclusive) and the persistent `attempted γ x` (`slotsCtx`, at `slotsN`).

The exported lemmas are `pendH_alloc`, `pendH_attempt`, `pendH_choice`/`pendH_fire` (writes),
`pendH_register`/`pendH_collect` (cache reads), `pendH_readAu` (the cache client's read update) and
`pendH_log_plan` (the plan of the changes a lower bound shows).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Store
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWkKV
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Orch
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

instance Input.countableH : Pos.Countable Input :=
  .ofInjective (fun x => Pos.Countable.encode (inT x)) (fun _ _ h => inT_inj (Pos.encode_inj h))

/-- **A registered reader**: its target revision `r`, its input `x`, its status variable `d` and its
collection token `t`. -/
structure RRec where
  r : Nat
  x : VIn kvAll
  d : GName
  t : GName

instance RRec.countable : Pos.Countable RRec :=
  .ofInjective (fun e : RRec => Pos.Countable.encode (e.r, e.x, e.d, e.t))
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; rfl)

/-- **The store's pinned fields** (`kvSys`'s): nothing compacted, the boot's base. -/
def BootForm (σ : KVState) : Prop := σ.compacted = 0 ∧ σ.base = bootBase

theorem BootForm.rev {σ : KVState} (h : BootForm σ) : σ.rev = σ.changes.length := by
  simp only [KVState.rev, h.1, Nat.zero_add]

/-- A state of the pinned fields is its log's (`kvLogOkTo`'s first conjunct). -/
theorem BootForm.logForm {σ : KVState} (h : BootForm σ) : σ = kvStateOf σ.log σ.leases := by
  obtain ⟨h1, h2⟩ := h
  cases σ with
  | mk c b ch l =>
    simp only at h1 h2
    subst h1 h2
    simp [kvStateOf, KVState.log, bootBase, mvcc.stateAt]

/-- remote's pending-writes relation at the base store `TSo`. -/
abbrev PendOkH := github_com.mit_pdos.etcd_grove.examples.lib.remote.PendOk TSo

/-- **What a fired reader learns**: the state `σr` it fired at has its target revision, the store's facts,
and its output `o` is the store's answer there. -/
def FiredOk (e : RRec) (σr : KVState) (o : VOut) : Prop :=
  σr.rev = e.r ∧ BootForm σr ∧ GoodKV σr ∧ kvGood (linkv.absSt σr) ∧
    o = (TSo.step (kvMi e.x) (linkv.absSt σr)).2

/-- A model input of a wire input that decodes to a Put. -/
theorem kvMi_put {G : InPred} {x : VIn G} {k v : GoString} (hx : decIn x.1 = some (.put k v)) :
    kvMi x = .put k v := by
  have h := kvMi_dec x
  rw [hx] at h
  exact (Option.some.inj h).symm

/-- A key's version one more than its own is not its entry. -/
theorem mstore_ver_ne (m : linkv.MStore GoString GoString) (k v : GoString) (w : w64) :
    m k ≠ some ⟨v, w, ((m k).map linkv.VR.ver).getD (W64 0) + W64 1⟩ := by
  intro h
  generalize hm : m k = o at h
  cases o with
  | none => cases h
  | some vr =>
    simp only [Option.some.injEq, Option.map_some, Option.getD_some] at h
    have h2 := congrArg linkv.VR.ver h
    simp only at h2
    bv_omega

/-- A put changes its key. -/
theorem mstore_put_ne (m : linkv.MStore GoString GoString) (r : Nat) (k v : GoString) :
    m.put r k v ≠ m := by
  intro h
  have h1 := congrFun h k
  simp only [linkv.MStore.put, ite_true] at h1
  exact mstore_ver_ne m k v _ h1.symm

/-- Two puts with the same effect are of the same key and value. -/
theorem mstore_put_inj (m : linkv.MStore GoString GoString) (r : Nat) (k k' v v' : GoString)
    (h : m.put r k' v' = m.put r k v) : k' = k ∧ v' = v := by
  by_cases hk : k' = k
  · subst hk
    have h1 := congrFun h k'
    simp only [linkv.MStore.put, ite_true, Option.some.injEq] at h1
    exact ⟨rfl, congrArg linkv.VR.val h1⟩
  · exfalso
    have h1 := congrFun h k
    simp only [linkv.MStore.put, ite_true, show k ≠ k' from Ne.symm hk, ite_false] at h1
    exact mstore_ver_ne m k v _ h1

/-- **A Put's commit at the cache's store** (see the file header): the far side's state after it is the
state before with the put's one change. -/
theorem putPins (σ σ' : KVState) (x : VIn isPut) {k v : GoString} (hx : decIn x.1 = some (.put k v))
    (hb : BootForm σ) (hb' : BootForm σ') (hcg : ChangesGen isPut σ')
    (hp : σ.changes <+: σ'.changes)
    (habs : linkv.absSt σ' = (TSo.step (kvMi x) (linkv.absSt σ)).1) :
    σ'.changes = σ.changes ++ [[mvcc.Change.put k v (W64 0)]] := by
  rw [kvMi_put hx] at habs
  have hrev : σ'.rev = σ.rev + 1 := congrArg linkv.MSt.rev habs
  have hkv : linkv.absM σ'.kvs = (linkv.absM σ.kvs).put (σ.rev + 1) k v := congrArg linkv.MSt.kv habs
  have hl : σ'.changes.length = σ.changes.length + 1 := by
    rw [hb.rev, hb'.rev] at hrev; exact hrev
  obtain ⟨t, ht⟩ := hp
  have htl : t.length = 1 := by
    rw [← ht, List.length_append] at hl; omega
  obtain ⟨cs, rfl⟩ : ∃ cs, t = [cs] := by
    match t, htl with
    | [cs], _ => exact ⟨cs, rfl⟩
  have hi : σ.changes.length < σ'.changes.length := by omega
  have hcs : σ'.changes[σ.changes.length] = cs := by simp [← ht]
  have hk' : σ'.kvs = mvcc.applyChanges (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs cs := by
    rw [KVState.kvs_eq σ', KVState.kvs_eq σ, ← ht, hb'.1, hb'.2, hb.1, hb.2, runFrom_append,
      hb.rev]
    simp only [Nat.zero_add]
  rcases changesGen_put hcg _ hi with h0 | ⟨x', k', v', -, h1⟩
  · exfalso
    rw [hcs] at h0
    subst h0
    have : σ'.kvs = σ.kvs := by rw [hk']; rfl
    rw [this] at hkv
    exact mstore_put_ne _ _ k v hkv.symm
  · rw [hcs] at h1
    subst h1
    have h2 : σ'.kvs = putKv (W64 ((σ.rev + 1 : Nat) : Int)) k' v' (W64 0) σ.kvs := by
      rw [hk']; rfl
    rw [h2, linkv.absM_putKv σ.kvs (KVState.kvs_sorted σ) (σ.rev + 1) k' v'] at hkv
    obtain ⟨rfl, rfl⟩ := mstore_put_inj _ _ k k' v v' hkv
    rw [← ht]

/-- **The plan's shape** (`planOk`'s): the first revision empty, every later one a single change. -/
def PlanShape (chs : List (List mvcc.Change)) : Prop :=
  ∀ i (h : i < chs.length), (i = 0 → chs[i] = []) ∧ (i ≠ 0 → chs[i].length = 1)

theorem PlanShape.prefix {l L : List (List mvcc.Change)} (hL : PlanShape L) (h : l <+: L) :
    PlanShape l := by
  intro i hi
  have hiL : i < L.length := Nat.lt_of_lt_of_le hi h.length_le
  have he : l[i] = L[i] := by
    obtain ⟨t, rfl⟩ := h
    simp [List.getElem_append_left hi]
  rw [he]
  exact hL i hiL

theorem PlanShape.boot : PlanShape [[]] := by
  intro i hi
  simp at hi
  subst hi
  simp

theorem PlanShape.snoc {chs : List (List mvcc.Change)} (h : PlanShape chs) (hne : chs ≠ [])
    (c : mvcc.Change) : PlanShape (chs ++ [[c]]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i chs.length with hl | hl
  · rw [List.getElem_append_left hl]; exact h i hl
  · have hi' : i = chs.length := by omega
    subst hi'
    have : chs.length ≠ 0 := by simpa using hne
    simp [this]

/-- **An abort at the cache's store**: the far side's state has the same changes. -/
theorem abortPins (σ σ' : KVState) (hb : BootForm σ) (hb' : BootForm σ')
    (hp : σ.changes <+: σ'.changes) (hrev : σ'.rev = σ.rev) : σ'.changes = σ.changes := by
  rw [hb.rev, hb'.rev] at hrev
  exact (hp.eq_of_length hrev.symm).symm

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

theorem pendHCtxN_kv : (↑pendHCtxN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  rw [← kvEop_mask]; exact pendHCtxN_sub

theorem pendHCtxN_top : (↑pendHCtxN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The mask a write's commit runs at (the server's invariants and the pending writes' open) contains the
readers' invariants. -/
theorem readHN_sub : (↑readHN : CoPset) ⊆ (⊤ \ kvEop) \ ↑pendHCtxN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨pendHN_mask p (nclose_subseteq pendHN "read" p hp), fun h' =>
    (mask_ndot_ne' pendHN "read" "ctx" (by decide) p hp |> (Std.LawfulSet.mem_diff).1).2 h'⟩

theorem readHN_top : (↑readHN : CoPset) ⊆ ⊤ \ ↑pendHCtxN := by
  intro p hp
  have := readHN_sub p hp
  rw [Std.LawfulSet.mem_diff] at this ⊢
  exact ⟨CoPset.mem_full, this.2⟩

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

section model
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
successful Put's `okFactK`. The invariant below reads only its model, so it is stated at `linkvtxnSG`
(the same model, at the global ghost state: `linAU`/`pendLib` at `cacheS γkm` are those at `linkvtxnSG`,
by `rfl`). -/
def cacheS (γkm : client.KMNames) : ModelSpec GF (linkv.PSet MS MI) where
  M := MH
  rep := (linkvtxnS (GF := GF)).rep
  ioOk i o := iprop(∃ (x : Input) (y : Output), ⌜i = boxIn x ∧ o = boxOut y ∧ ValidIn x⌝ ∗
    putFact γkm x y)
  ioOk_pers _ _ := by infer_instance

end model

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- lintest's linearization point for the input `x` (remote's `linAU` at the cache's model and mask; at
`linkvtxnSG`, whose model is `cacheS γkm`'s). -/
abbrev linAUH (_γkm : client.KMNames) (γ : PendHNames) (x : Input) (K : GoInterface → IProp GF) :
    IProp GF :=
  linAU (linkvtxnSG (GF := GF)) γ.pn EappH (boxIn x) K

/-- lintest's `libState` (remote's `pendLib` at the cache's model, `linkvtxnSG`'s). -/
abbrev pendLibH (_γkm : client.KMNames) (γ : PendHNames) (s : linkv.PSet MS MI) : IProp GF :=
  pendLib (linkvtxnSG (GF := GF)) γ.pn s

/-- **A reader's invariant's contents** (see the file header). -/
def readerBody (γkm : client.KMNames) (γ : PendHNames) (e : RRec) (K : GoInterface → IProp GF) :
    IProp GF :=
  iprop((linAUH γkm γ e.x.1 K ∗ £ 1 ∗ dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option VOut)) ∨
    (∃ (o : VOut) (σr : KVState), dghostVar e.d DFrac.discard (some o) ∗
      monoListLbOwn γkm.ch σr.changes ∗ ⌜FiredOk e σr o⌝ ∗ (K (boxOut o.1) ∨ token e.t)))

/-- **A reader's invariant** (persistent). -/
def readerInv (γkm : client.KMNames) (γ : PendHNames) (e : RRec) (K : GoInterface → IProp GF) :
    IProp GF :=
  inv readHN (readerBody γkm γ e K)

instance readerInv_persistent γkm γ e K : Persistent (readerInv (GF := GF) γkm γ e K) := by
  unfold readerInv; infer_instance

/-- **A reader's entry in the registry** when the KV is at revision `rv` (see the file header). -/
def readerEntry (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec) : IProp GF :=
  if rv < e.r then
    iprop(£ 1 ∗ (∃ K, readerInv γkm γ e K) ∗
      dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option VOut) ∗
      ⌜TSo.isWrite (kvMi e.x) = false⌝)
  else iprop(∃ o : VOut, dghostVar e.d DFrac.discard (some o))

/-- **The input `x` was attempted in the slot `(c, j)`** (persistent). -/
def attemptedAt (γ : PendHNames) (c j : Nat) (x : Input) : IProp GF :=
  ghostMapElem (K := Nat × Nat) (V := Input) γ.a (c, j) DFrac.discard x

/-- **The input `x` was attempted** (persistent). -/
def attempted (γ : PendHNames) (x : Input) : IProp GF := iprop(∃ c j, attemptedAt γ c j x)

instance attemptedAt_persistent γ c j x : Persistent (attemptedAt (GF := GF) γ c j x) := by
  unfold attemptedAt; infer_instance

instance attempted_persistent γ x : Persistent (attempted (GF := GF) γ x) := by
  unfold attempted; infer_instance

/-- **A Put of `k ↦ v` was attempted** (persistent). -/
def attemptedPut (γ : PendHNames) (k v : GoString) : IProp GF :=
  iprop(∃ x : Input, ⌜decIn x = some (.put k v)⌝ ∗ attempted γ x)

instance attemptedPut_persistent γ k v : Persistent (attemptedPut (GF := GF) γ k v) := by
  unfold attemptedPut; infer_instance

/-- **The slot `(c, j)`, unused** (exclusive). -/
def slotTok (γ : PendHNames) (c j : Nat) : IProp GF :=
  ghostMapElem (K := Nat × Nat) (V := Bool) γ.t (c, j) (DFrac.own 1) false

/-- **The slot `(c, j)`, used by the input `x`** (exclusive). -/
def slotUsed (γ : PendHNames) (c j : Nat) (x : Input) : IProp GF :=
  iprop(ghostMapElem (K := Nat × Nat) (V := Bool) γ.t (c, j) (DFrac.own 1) true ∗ attemptedAt γ c j x)

/-- The slots' invariant's contents: the slots `L`, each unused or used, the attempts at the used ones. -/
def slotsBody (γ : PendHNames) (L : List (Nat × Nat)) : IProp GF :=
  iprop(∃ (T : GMap (Nat × Nat) Bool) (A : GMap (Nat × Nat) Input), ghostMapAuth γ.t 1 T ∗
    ghostMapAuth γ.a 1 A ∗
    ⌜(∀ k, T !! k = some false → A !! k = none) ∧ (∀ k, A !! k ≠ none → T !! k = some true) ∧
      (∀ k, T !! k ≠ none → k ∈ L)⌝)

instance slotsBody_timeless γ L : Timeless (slotsBody (GF := GF) γ L) := by
  unfold slotsBody; infer_instance

/-- **The slots' invariant** (persistent). -/
def slotsCtx (γ : PendHNames) (L : List (Nat × Nat)) : IProp GF := inv slotsN (slotsBody γ L)

instance slotsCtx_persistent γ L : Persistent (slotsCtx (GF := GF) γ L) := by
  unfold slotsCtx; infer_instance

/-- **The plan**: the first revision (the boot's) is empty, every later one has one change, and every change
of `chs` is the put (lease `0`) of an attempted Put input (persistent). -/
def planOk (γ : PendHNames) (chs : List (List mvcc.Change)) : IProp GF :=
  iprop(⌜PlanShape chs⌝ ∗ [∗list] cs ∈ chs, [∗list] c ∈ cs,
    ∃ k v, ⌜c = mvcc.Change.put k v (W64 0)⌝ ∗ attemptedPut γ k v)

instance planOk_persistent γ chs : Persistent (planOk (GF := GF) γ chs) := by
  unfold planOk; infer_instance

instance planOk_timeless γ chs : Timeless (planOk (GF := GF) γ chs) := by
  unfold planOk attemptedPut attempted attemptedAt; infer_instance

/-- **The invariant's facts** (see the file header). -/
def HOk (c : HSt) : Prop :=
  run MH MH.init c.h = some c.s ∧ PendOkH c.s (linkv.absSt c.σ) c.M c.nx ∧
    GoodKV c.σ ∧ kvGood (linkv.absSt c.σ) ∧ ChangesGen isPut c.σ ∧ BootForm c.σ ∧ 1 ≤ c.σ.rev

/-- **The invariant's contents** (see the file header). -/
def pendBodyH (γkm : client.KMNames) (γ : PendHNames) : IProp GF :=
  iprop(∃ c : HSt, ghostVar γ.pn.s (1 : Qp).half c.h ∗ etcdKV γkm.kv c.σ ∗
    monoListAuthOwn γkm.ch 1 c.σ.changes ∗ ghostMapAuth γ.pn.p 1 c.M ∗ monoListAuthOwn γ.r 1 c.rs ∗
    ⌜HOk c⌝ ∗ planOk γ c.σ.changes ∗ [∗list] e ∈ c.rs, readerEntry γkm γ c.σ.rev e)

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

section lawsG
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### The invariant's pieces -/

/-- Opening the invariant: its timeless part, and each reader's entry under a later. -/
theorem bodyH_open (γkm : client.KMNames) (γ : PendHNames) :
    ▷ pendBodyH (GF := GF) γkm γ ⊢ ◇ ∃ c : HSt, ghostVar γ.pn.s (1 : Qp).half c.h ∗
      etcdKV γkm.kv c.σ ∗ monoListAuthOwn γkm.ch 1 c.σ.changes ∗ ghostMapAuth γ.pn.p 1 c.M ∗
      monoListAuthOwn γ.r 1 c.rs ∗ ⌜HOk c⌝ ∗ planOk γ c.σ.changes ∗
      [∗list] e ∈ c.rs, ▷ readerEntry γkm γ c.σ.rev e := by
  iintro H
  iunfold pendBodyH at H
  imod (later_exists_except0 (PROP := IProp GF)) $$ H with ⟨%c, H⟩
  icases H with ⟨>Hv, >Hσ, >Hch, >Hm, >Hrs, >%Hok, >#Hp, Hl⟩
  ihave Hl := BigSepL.bigSepL_later.1 $$ Hl
  imodintro
  iexists c
  iframe Hv Hσ Hch Hm Hrs Hp Hl
  ipureintro; exact Hok

/-- Closing the invariant at the state `⟨h, s, σ, M, nx, rs⟩`. -/
theorem bodyH_close (γkm : client.KMNames) (γ : PendHNames) (h : List OpV) (s : linkv.PSet MS MI)
    (σ : KVState) (M : GMap Nat MI) (nx : Nat) (rs : List RRec) (Hok : HOk ⟨h, s, σ, M, nx, rs⟩)
    (chs : List (List mvcc.Change)) (rv : Nat) (hchs : chs = σ.changes) (hrv : rv = σ.rev) :
    ghostVar γ.pn.s (1 : Qp).half h ∗ etcdKV γkm.kv σ ∗ monoListAuthOwn γkm.ch 1 σ.changes ∗
      ghostMapAuth γ.pn.p 1 M ∗ monoListAuthOwn γ.r 1 rs ∗ planOk γ chs ∗
      ([∗list] e ∈ rs, ▷ readerEntry γkm γ rv e) ⊢ ▷ pendBodyH (GF := GF) γkm γ := by
  subst hchs hrv
  iintro ⟨Hv, Hσ, Hch, Hm, Hrs, #Hp, Hl⟩
  ihave Hl := BigSepL.bigSepL_later.2 $$ Hl
  inext
  iunfold pendBodyH
  iexists ⟨h, s, σ, M, nx, rs⟩
  iframe Hv Hσ Hch Hm Hrs Hp Hl
  ipureintro; exact Hok

/-- An unfired entry. -/
theorem entry_unfired (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec)
    (K : GoInterface → IProp GF) (h : rv < e.r) (hrd : TSo.isWrite (kvMi e.x) = false) :
    £ 1 ∗ readerInv γkm γ e K ∗ dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option VOut) ⊢
      readerEntry γkm γ rv e := by
  simp only [readerEntry, h, ↓reduceIte]
  iintro ⟨Hlc, #HI, Hd⟩
  iframe Hlc Hd
  isplitl []
  · iexists K; iexact HI
  · ipureintro; exact hrd

/-- A fired entry. -/
theorem entry_fired_intro (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec) (o : VOut)
    (h : ¬ rv < e.r) :
    dghostVar e.d DFrac.discard (some o) ⊢ readerEntry (GF := GF) γkm γ rv e := by
  simp only [readerEntry, h, ↓reduceIte]
  iintro #Hd
  iexists o; iexact Hd

/-- A fired entry's status, kept. -/
theorem entry_fired (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec) (h : ¬ rv < e.r) :
    ▷ readerEntry (GF := GF) γkm γ rv e ⊢
      ◇ (▷ readerEntry γkm γ rv e ∗ ∃ o : VOut, dghostVar e.d DFrac.discard (some o)) := by
  simp only [readerEntry, h, ↓reduceIte]
  iintro H
  imod (later_exists_except0 (PROP := IProp GF)) $$ H with ⟨%o, >#Hd⟩
  imodintro
  isplitl []
  · inext; iexists o; iexact Hd
  · iexists o; iexact Hd

/-- The far side's state: the KV's, of the store's facts, its changes after a lower bound's. -/
theorem sysOut (γkm : client.KMNames) (st : MS) (l : List (List mvcc.Change)) :
    (kvR (GF := GF) isPut γkm.kv γkm.ch).sysState st ∗ monoListLbOwn γkm.ch l ⊢
      ∃ σ : KVState, etcdKV γkm.kv σ ∗ monoListAuthOwn γkm.ch 1 σ.changes ∗
        ⌜GoodKV σ ∧ linkv.absSt σ = st ∧ kvGood st ∧ ChangesGen isPut σ ∧ BootForm σ ∧
          l <+: σ.changes⌝ := by
  show kvSys isPut γkm.kv γkm.ch st ∗ _ ⊢ _
  iintro ⟨Hs, #Hl⟩
  iunfold kvSys at Hs
  icases Hs with ⟨%σ, Hσ, Hch, %Hf⟩
  ihave %Hp := mono_list_auth_lb_valid γkm.ch 1 σ.changes l $$ Hch Hl
  iexists σ
  iframe Hσ Hch
  ipureintro
  exact ⟨Hf.1, Hf.2.1, Hf.2.2.1, Hf.2.2.2.1, ⟨Hf.2.2.2.2.1, Hf.2.2.2.2.2⟩, Hp.2⟩

/-- The far side's state from the KV's. -/
theorem sysIn (γkm : client.KMNames) (σ : KVState)
    (h : GoodKV σ ∧ kvGood (linkv.absSt σ) ∧ ChangesGen isPut σ ∧ BootForm σ) :
    etcdKV γkm.kv σ ∗ monoListAuthOwn γkm.ch 1 σ.changes ⊢
      (kvR (GF := GF) isPut γkm.kv γkm.ch).sysState (linkv.absSt σ) := by
  show _ ⊢ kvSys isPut γkm.kv γkm.ch _
  iintro ⟨Hσ, Hch⟩
  iunfold kvSys
  iexists σ
  iframe Hσ Hch
  ipureintro
  exact ⟨h.1, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A prefix of a plan is a plan. -/
theorem planOk_prefix (γ : PendHNames) {l L : List (List mvcc.Change)} (h : l <+: L) :
    planOk (GF := GF) γ L ⊢ planOk γ l := by
  unfold planOk
  iintro ⟨%Hs, H⟩
  isplitr
  · ipureintro; exact Hs.prefix h
  obtain ⟨t, rfl⟩ := h
  ihave ⟨H1, -⟩ := BigSepL.bigSepL_append.1 $$ H
  iexact H1

/-- The boot's changes are a plan. -/
theorem planOk_boot (γ : PendHNames) : ⊢ planOk (GF := GF) γ [[]] := by
  unfold planOk
  isplitr
  · ipureintro; exact PlanShape.boot
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply BigSepL.bigSepL_nil.2; iempintro
  · iapply BigSepL.bigSepL_nil.2; iempintro

end lawsG

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- A plan extended by an attempted Put's change. -/
theorem planOk_snoc (γ : PendHNames) (chs : List (List mvcc.Change)) (x : Input) {k v : GoString}
    (hx : decIn x = some (.put k v)) (hne : chs ≠ []) :
    planOk (GF := GF) γ chs ∗ attempted γ x ⊢ planOk γ (chs ++ [[mvcc.Change.put k v (W64 0)]]) := by
  unfold planOk
  iintro ⟨⟨%Hs, #Hp⟩, #Ha⟩
  isplitr
  · ipureintro; exact Hs.snoc hne _
  iapply BigSepL.bigSepL_snoc.2
  iframe Hp
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iexists k, v
    isplitr
    · ipureintro; rfl
    · iunfold attemptedPut
      iexists x
      iframe Ha
      ipureintro; exact hx
  · iapply BigSepL.bigSepL_nil.2; iempintro

/-! ### Committing lintest's updates -/

/-- **lintest's update committed** at a step of the model from the state its history reaches (remote's
`pend_commit_core`, without the store): the history extended, and lintest's continuation. -/
theorem commitH_core (γkm : client.KMNames) (γ : PendHNames) (x : Input) (o : GoInterface)
    (K : GoInterface → IProp GF) (E : CoPset) (hsub : ⊤ \ EappH ⊆ E) (h : List OpV)
    (s0 s1 : linkv.PSet MS MI) (Hr : run MH MH.init h = some s0)
    (Hst : MH.step s0 (boxIn x, o) = some s1) :
    ⊢ linAUH γkm γ x K -∗ ghostVar γ.pn.s (1 : Qp).half h -∗
      |={E, ∅}=> ghostVar γ.pn.s (1 : Qp).half (h ++ [(boxIn x, o)]) ∗
        ⌜run MH MH.init (h ++ [(boxIn x, o)]) = some s1⌝ ∗ |={∅, E}=> K o := by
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
  imod ghostVar_update_halves (h ++ [(boxIn x, o)]) γ.pn.s h h $$ Hv Hl with ⟨Hv, Hl⟩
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
theorem readStep {G : InPred} (γk : KVNames) (γc : GName) (x : VIn G)
    (hrd : TSo.isWrite (kvMi x) = false) {s : linkv.PSet MS MI} {st : MS} {M : GMap Nat MI}
    {nx : Nat} (H : PendOkH s st M nx) (hg : kvGood st) :
    ∃ s', MH.step s (boxIn x.1, boxOut (TSo.step (kvMi x) st).2.1) = some s' ∧
      PendOkH s' st M nx := by
  obtain ⟨s', h1, h2⟩ := (kvPendDec (GF := GF) G γk γc).pendOk_ok H hg x
  have hst : (TSo.step (kvMi x) st).1 = st := linkv.mStep_read wks (kvMi x) st hrd
  refine ⟨s', h1, ?_⟩
  have h2' : PendOkH s' (TSo.step (kvMi x) st).1 M nx := h2
  rw [hst] at h2'
  exact h2'

/-! ### Firing the readers -/

/-- **One reader fired** at its target, the KV's new revision (see the file header). -/
theorem fireOne (γkm : client.KMNames) (γ : PendHNames) (E : CoPset) (hR : ↑readHN ⊆ E)
    (hsub : ⊤ \ EappH ⊆ E \ ↑readHN) (rv : Nat) (σ' : KVState) (e : RRec) (he : rv < e.r)
    (he' : e.r = σ'.rev) (hσ' : BootForm σ' ∧ GoodKV σ' ∧ kvGood (linkv.absSt σ'))
    (h : List OpV) (s : linkv.PSet MS MI) (M : GMap Nat MI) (nx : Nat)
    (Hok : run MH MH.init h = some s ∧ PendOkH s (linkv.absSt σ') M nx) :
    ▷ readerEntry γkm γ rv e ∗ ghostVar γ.pn.s (1 : Qp).half h ∗ monoListLbOwn γkm.ch σ'.changes ⊢
      |={E}=> ▷ readerEntry γkm γ σ'.rev e ∗ ∃ h' s', ghostVar γ.pn.s (1 : Qp).half h' ∗
        ⌜run MH MH.init h' = some s' ∧ PendOkH s' (linkv.absSt σ') M nx⌝ := by
  have he2 : ¬ σ'.rev < e.r := by omega
  have hsimp : readerEntry (GF := GF) γkm γ rv e = iprop(£ 1 ∗ (∃ K, readerInv γkm γ e K) ∗
      dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option VOut) ∗
      ⌜TSo.isWrite (kvMi e.x) = false⌝) := by
    simp only [readerEntry, he, ↓reduceIte]
  rw [hsimp]
  iintro ⟨He, Hv, #Hlb⟩
  icases He with ⟨>Hlc, HI, >Hd, >%hrd⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ HI with ⟨%K, HI⟩
  imod (lc_fupd_elim_later (E := E) (P := readerInv γkm γ e K)) $$ Hlc HI with #HI
  iunfold readerInv at HI
  iinv HI with Hc Hclose
  try (exact hR)
  iunfold readerBody at Hc
  icases Hc with (⟨HU, >Hlc, >Hd'⟩ | Hc)
  · imod (lc_fupd_elim_later (E := E \ ↑readHN) (P := linAUH γkm γ e.x.1 K)) $$ Hlc HU with HU
    obtain ⟨s', Hst, Hok'⟩ := readStep (GF := GF) γkm.kv γkm.ch e.x hrd Hok.2 hσ'.2.2
    imod commitH_core γkm γ e.x.1 _ K (E \ ↑readHN) hsub h s s' Hok.1 Hst $$ HU Hv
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
      iapply entry_fired_intro γkm γ σ'.rev e _ he2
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

/-- An entry that does not fire is the same at the new revision. -/
theorem keepOne (γkm : client.KMNames) (γ : PendHNames) (rv rv' : Nat) (e : RRec)
    (hrev : rv' = rv + 1) (hn : ¬ (rv < e.r ∧ e.r = rv')) :
    readerEntry (GF := GF) γkm γ rv e ⊢ readerEntry γkm γ rv' e := by
  by_cases h : rv < e.r
  · have h' : rv' < e.r := by omega
    simp only [readerEntry, h, h', ↓reduceIte]
    exact .rfl
  · have h' : ¬ rv' < e.r := by omega
    simp only [readerEntry, h, h', ↓reduceIte]
    exact .rfl

/-- **Every reader whose target is the KV's new revision fired** (`fireOne`, `keepOne`). -/
theorem fireAll (γkm : client.KMNames) (γ : PendHNames) (E : CoPset) (hR : ↑readHN ⊆ E)
    (hsub : ⊤ \ EappH ⊆ E \ ↑readHN) (rv : Nat) (σ' : KVState) (hrev : σ'.rev = rv + 1)
    (hσ' : BootForm σ' ∧ GoodKV σ' ∧ kvGood (linkv.absSt σ')) (M : GMap Nat MI) (nx : Nat) :
    ∀ (rs : List RRec) (h : List OpV) (s : linkv.PSet MS MI),
      (run MH MH.init h = some s ∧ PendOkH s (linkv.absSt σ') M nx) →
      ([∗list] e ∈ rs, ▷ readerEntry γkm γ rv e) ∗ ghostVar γ.pn.s (1 : Qp).half h ∗
        monoListLbOwn γkm.ch σ'.changes ⊢
      |={E}=> ([∗list] e ∈ rs, ▷ readerEntry γkm γ σ'.rev e) ∗ ∃ h' s',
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
    by_cases hf : rv < e.r ∧ e.r = σ'.rev
    · imod fireOne γkm γ E hR hsub rv σ' e hf.1 hf.2 hσ' h s M nx Hok $$ [He Hv]
        with ⟨He, %h1, %s1, Hv, %Hok1⟩
      · iframe He Hv Hlb
      imod fireAll γkm γ E hR hsub rv σ' hrev hσ' M nx rs h1 s1 Hok1 $$ [Hl Hv]
        with ⟨Hl, Hr⟩
      · iframe Hl Hv Hlb
      imodintro
      iframe Hr
      iapply BigSepL.bigSepL_cons.2
      iframe He Hl
    · imod fireAll γkm γ E hR hsub rv σ' hrev hσ' M nx rs h s Hok $$ [Hl Hv]
        with ⟨Hl, Hr⟩
      · iframe Hl Hv Hlb
      imodintro
      iframe Hr
      iapply BigSepL.bigSepL_cons.2
      iframe Hl
      inext
      iapply keepOne γkm γ rv σ'.rev e hrev hf $$ He

/-! ### A write's commit -/

/-- **After a Put's commit at the far side** (the state `σ'` it returns): the plan extended, the readers
at the new revision fired, the invariant closed (see the file header). -/
theorem putClose (γkm : client.KMNames) (γ : PendHNames) (x : VIn isPut) {k v : GoString}
    (hx : decIn x.1 = some (.put k v)) (c : HSt) (Hok : HOk c) (h1 : List OpV)
    (s1 : linkv.PSet MS MI) (M1 : GMap Nat MI) (Hr1 : run MH MH.init h1 = some s1)
    (Hp1 : PendOkH s1 (TSo.step (kvMi x) (linkv.absSt c.σ)).1 M1 c.nx) (σ' : KVState)
    (Hf : GoodKV σ' ∧ linkv.absSt σ' = (TSo.step (kvMi x) (linkv.absSt c.σ)).1 ∧
      kvGood (TSo.step (kvMi x) (linkv.absSt c.σ)).1 ∧ ChangesGen isPut σ' ∧ BootForm σ' ∧
      c.σ.changes <+: σ'.changes) :
    ghostVar γ.pn.s (1 : Qp).half h1 ∗ etcdKV γkm.kv σ' ∗ monoListAuthOwn γkm.ch 1 σ'.changes ∗
      ghostMapAuth γ.pn.p 1 M1 ∗ monoListAuthOwn γ.r 1 c.rs ∗ planOk γ c.σ.changes ∗
      ([∗list] e ∈ c.rs, ▷ readerEntry γkm γ c.σ.rev e) ∗ attempted γ x.1 ⊢
    |={(⊤ \ (kvR (GF := GF) isPut γkm.kv γkm.ch).Eop) \ ↑pendHCtxN}=> ▷ pendBodyH (GF := GF) γkm γ ∗
      monoListLbOwn γkm.ch σ'.changes ∗
      ⌜σ'.changes = c.σ.changes ++ [[mvcc.Change.put k v (W64 0)]] ∧ σ'.rev = c.σ.rev + 1⌝ := by
  obtain ⟨hg', habs, hk', hcg', hb', hpre⟩ := Hf
  obtain ⟨-, -, -, -, -, hb, h1r⟩ := Hok
  have hch := putPins c.σ σ' x hx hb hb' hcg' hpre habs
  have hrev : σ'.rev = c.σ.rev + 1 := by
    rw [hb.rev, hb'.rev, hch, List.length_append, List.length_singleton]
  rw [← habs] at Hp1 hk'
  iintro ⟨Hv, Hσ, Hch, Hm, Hrs, #Hp, Hl, #Hatt⟩
  ihave #Hlb := monoListLbOwn_get γkm.ch 1 σ'.changes $$ Hch
  imod fireAll γkm γ ((⊤ \ (kvR (GF := GF) isPut γkm.kv γkm.ch).Eop) \ ↑pendHCtxN) readHN_sub eappH_subR c.σ.rev σ' hrev ⟨hb', hg', hk'⟩ M1 c.nx c.rs h1 s1
    ⟨Hr1, Hp1⟩ $$ [Hl Hv] with ⟨Hl, %h2, %s2, Hv, %Hok2⟩
  · iframe Hl Hv Hlb
  have hne : c.σ.changes ≠ [] := by
    intro h0; have := hb.rev; rw [h0] at this; simp at this; omega
  ihave #Hp' := planOk_snoc γ c.σ.changes x.1 hx hne $$ [Hp Hatt]
  · iframe Hp Hatt
  imodintro
  iframe Hlb
  isplitl
  · iapply bodyH_close γkm γ h2 s2 σ' M1 c.nx c.rs
      ⟨Hok2.1, Hok2.2, hg', hk', hcg', hb', show 1 ≤ σ'.rev by omega⟩ _ σ'.rev hch.symm rfl
    iframe Hv Hσ Hch Hm Hrs Hp' Hl
  · ipureintro; exact ⟨hch, hrev⟩

/-- After an abort at the far side: the invariant closed, the same. -/
theorem abortClose (γkm : client.KMNames) (γ : PendHNames) (c : HSt) (Hok : HOk c) :
    (kvR (GF := GF) isPut γkm.kv γkm.ch).sysState (linkv.absSt c.σ) ∗ monoListLbOwn γkm.ch c.σ.changes ∗
      ghostVar γ.pn.s (1 : Qp).half c.h ∗ ghostMapAuth γ.pn.p 1 c.M ∗ monoListAuthOwn γ.r 1 c.rs ∗
      planOk γ c.σ.changes ∗ ([∗list] e ∈ c.rs, ▷ readerEntry γkm γ c.σ.rev e) ⊢
    ▷ pendBodyH (GF := GF) γkm γ := by
  iintro ⟨Hs, #Hlb, Hv, Hm, Hrs, #Hp, Hl⟩
  icases sysOut γkm _ _ $$ [Hs] with ⟨%σ', Hσ, Hch, %Hf⟩
  · iframe Hs Hlb
  obtain ⟨hg', habs, hk', hcg', hb', hpre⟩ := Hf
  obtain ⟨Hr, Hpo, -, -, -, hb, h1r⟩ := Hok
  have hrev : σ'.rev = c.σ.rev := congrArg linkv.MSt.rev habs
  have hch := abortPins c.σ σ' hb hb' hpre hrev
  rw [← habs] at Hpo hk'
  iapply bodyH_close γkm γ c.h c.s σ' c.M c.nx c.rs ⟨Hr, Hpo, hg', hk', hcg', hb', show 1 ≤ σ'.rev by omega⟩
    c.σ.changes c.σ.rev hch.symm hrev.symm
  iframe Hv Hσ Hch Hm Hrs Hp Hl

/-- The output of a Put at a good state: its revision the next, not the unknown one. -/
theorem putOut (x : VIn isPut) {k v : GoString} (hx : decIn x.1 = some (.put k v)) (st : MS)
    (hg : kvGood st) :
    ((TSo.step (kvMi x) st).2).1.Rev' = W64 ((st.rev + 1 : Nat) : Int) := by
  have h := (kvOut_good x st hg).1
  have h2 : ((TSo.step (kvMi x) st).2).1 = outOf (TS.step (kvMi x) st).2 := h
  rw [h2, outOf_rev, kvMi_put hx]
  rfl

/-- **A successful Put's fact**, from the changes after its commit. -/
theorem putFact_put (γkm : client.KMNames) (x : VIn isPut) {k v : GoString}
    (hx : decIn x.1 = some (.put k v)) (σ σ' : KVState) (hb : BootForm σ) (h1r : 1 ≤ σ.rev)
    (hk : kvGood (linkv.absSt σ)) (hk' : (σ.rev + 1) < 2 ^ 63)
    (hch : σ'.changes = σ.changes ++ [[mvcc.Change.put k v (W64 0)]]) :
    monoListLbOwn γkm.ch σ'.changes ⊢
      putFact (GF := GF) γkm x.1 ((TSo.step (kvMi x) (linkv.absSt σ)).2).1 := by
  have hrev := putOut x hx (linkv.absSt σ) hk
  have herr := ((TSo.step (kvMi x) (linkv.absSt σ)).2).2.1
  unfold putFact
  rw [hx]
  simp only [herr, ↓reduceIte]
  unfold etcd_partition.okFactK etcd_partition.revAtK
  have hz : sint.Z (W64 ((σ.rev + 1 : Nat) : Int)) = σ.rev + 1 := by word
  have hrr : (linkv.absSt σ).rev = σ.rev := rfl
  rw [hrev, hrr, hz]
  iintro #Hlb
  isplitr
  · ipureintro; omega
  iexists σ'.changes
  iframe Hlb
  ipureintro
  rw [hch, show ((σ.rev : Int) + 1).toNat = σ.changes.length + 1 by rw [hb.rev]; omega]
  simp

/-! ### The writes -/

/-- **A pending write's update with no result**: it takes effect (once: its token), firing the readers at
the new revision. -/
theorem pendH_fire (γkm : client.KMNames) (γ : PendHNames) (n : Nat) (x : VIn isPut) {k v : GoString}
    (hx : decIn x.1 = some (.put k v)) :
    ⊢ pendCtxH (GF := GF) γkm γ -∗ attempted γ x.1 -∗
      github_com.mit_pdos.etcd_grove.examples.lib.remote.pendTok (Gg := hG.goose_globalGS) γ.pn n (kvMi x) -∗
      lin (Gg := hG.goose_globalGS) (kvR isPut γkm.kv γkm.ch) x (fun _ => iprop(True)) := by
  iintro #Hinv #Hatt Htok
  unfold lin
  iauintro
  unfold atomic_acc
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_sub)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  unfold github_com.mit_pdos.etcd_grove.examples.lib.remote.pendTok
  icases ghost_map_lookup $$ Hm Htok with %hn
  ihave #Hlb0 := monoListLbOwn_get γkm.ch 1 c.σ.changes $$ Hch
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists linkv.absSt c.σ
  isplitl [Hσ Hch]
  · iapply sysIn γkm c.σ ⟨Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1⟩
    iframe Hσ Hch
  isplit
  · -- abort: nothing moved
    iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hs Hv Hm Hrs Hl] with -
    · iapply abortClose γkm γ c Hok
      iframe Hs Hlb0 Hv Hm Hrs Hp Hl
    imodintro
    iexact Htok
  iintro Hs
  imod Hclose2 with -
  icases sysOut γkm _ _ $$ [Hs] with ⟨%σ', Hσ, Hch, %Hf⟩
  · iframe Hs Hlb0
  imod ghost_map_delete $$ Hm Htok with Hm
  have Hp1 := pendOk_fire Hok.2.1 n (kvMi x) hn
  imod putClose γkm γ x hx c Hok c.h c.s _ Hok.1 Hp1 σ' Hf $$ [Hv Hσ Hch Hm Hrs Hl]
    with ⟨Hb, -, -⟩
  · iframe Hv Hσ Hch Hm Hrs Hp Hl Hatt
  imod Hclose $$ [Hb] with -
  · iexact Hb
  imodintro
  itrivial

/-- **The writer's choice** for `Do` (remote's `pend_choice` for a Put of the attempted input `x`): from
lintest's update for `x` (with a later credit), and the bytes `bs` `Do`'s prophecy says the answer will
have, either the update committing it at the far side's one firing, which fires the readers at the new
revision and gives, with lintest's continuation, the Put's fact (`putFact`); or, if no answer will come, a
commit now as pending and the update with no result (`pendH_fire`). -/
theorem pendH_choice (γkm : client.KMNames) (γ : PendHNames) (x : VIn isPut) {k v : GoString}
    (hx : decIn x.1 = some (.put k v)) (K : GoInterface → IProp GF) :
    ⊢ pendCtxH γkm γ -∗ attempted γ x.1 -∗ £ 1 -∗ ▷ linAUH γkm γ x.1 K -∗
      ∀ (known : Bool) (bs : List w8), |={⊤}=> if known then
        (∃ Φb : VOut → IProp GF, slotUpd (Gg := hG.goose_globalGS) (kvR isPut γkm.kv γkm.ch) x Φb ∗
          (∀ o, ⌜(kvR (GF := GF) isPut γkm.kv γkm.ch).encOut ((kvR (GF := GF) isPut γkm.kv γkm.ch).ov o) = bs⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗
            K (boxOut o.1) ∗ putFact γkm x.1 o.1))
        else (K ((kvR (GF := GF) isPut γkm.kv γkm.ch).unk x) ∗ lin (Gg := hG.goose_globalGS) (kvR isPut γkm.kv γkm.ch) x (fun _ => iprop(True))) := by
  have hw : TSo.isWrite (kvMi x) = true := by rw [kvMi_put hx]; rfl
  iintro #Hinv #Hatt Hlc HU %known %bs
  cases known with
  | true =>
    simp only [↓reduceIte]
    imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γkm γ x.1 K)) $$ Hlc HU with HU
    imodintro
    iexists (fun o => iprop(K (boxOut o.1) ∗ putFact γkm x.1 o.1))
    isplitl [HU]
    · rw [slotUpd_write (kvR (GF := GF) isPut γkm.kv γkm.ch) hw]
      unfold lin
      iauintro
      unfold atomic_acc
      iunfold pendCtxH at Hinv
      iinv Hinv with Hi Hclose
      try (exact pendHCtxN_sub)
      imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
      ihave #Hlb0 := monoListLbOwn_get γkm.ch 1 c.σ.changes $$ Hch
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hclose2
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists linkv.absSt c.σ
      isplitl [Hσ Hch]
      · iapply sysIn γkm c.σ ⟨Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1⟩
        iframe Hσ Hch
      isplit
      · -- abort: nothing moved
        iintro Hs
        imod Hclose2 with -
        imod Hclose $$ [Hs Hv Hm Hrs Hl] with -
        · iapply abortClose γkm γ c Hok
          iframe Hs Hlb0 Hv Hm Hrs Hp Hl
        imodintro
        iexact HU
      iintro Hs
      imod Hclose2 with -
      icases sysOut γkm _ _ $$ [Hs] with ⟨%σ', Hσ, Hch, %Hf⟩
      · iframe Hs Hlb0
      obtain ⟨s1, Hst, Hp1⟩ := (kvPendDec (GF := GF) isPut γkm.kv γkm.ch).pendOk_ok Hok.2.1
        Hok.2.2.2.1 x
      imod commitH_core γkm γ x.1 _ K ((⊤ \ (kvR (GF := GF) isPut γkm.kv γkm.ch).Eop) \ ↑pendHCtxN) eappH_sub c.h c.s s1
        Hok.1 Hst $$ HU Hv
        with ⟨Hv, %Hr1, HK⟩
      imod HK with HK
      imod putClose γkm γ x hx c Hok _ s1 c.M Hr1 Hp1 σ' Hf $$ [Hv Hσ Hch Hm Hrs Hl]
        with ⟨Hb, #Hlb', %Hc⟩
      · iframe Hv Hσ Hch Hm Hrs Hp Hl Hatt
      imod Hclose $$ [Hb] with -
      · iexact Hb
      imodintro
      have hK : K ((kvR (GF := GF) isPut γkm.kv γkm.ch).ov
          ((kvR (GF := GF) isPut γkm.kv γkm.ch).B.step ((kvR (GF := GF) isPut γkm.kv γkm.ch).mi x)
            (linkv.absSt c.σ)).2) ⊢
          K (boxOut ((kvR (GF := GF) isPut γkm.kv γkm.ch).B.step
            ((kvR (GF := GF) isPut γkm.kv γkm.ch).mi x) (linkv.absSt c.σ)).2.1) := .rfl
      ihave HK := hK $$ HK
      isplitl [HK]
      · iexact HK
      have hk2 : (c.σ.rev + 1) < 2 ^ 63 := by
        have h3 : kvGood (TSo.step (kvMi x) (linkv.absSt c.σ)).1 := Hf.2.2.1
        have h4 : (TSo.step (kvMi x) (linkv.absSt c.σ)).1.rev = c.σ.rev + 1 := by
          rw [kvMi_put hx]; rfl
        unfold kvGood at h3
        rw [h4] at h3
        exact h3.1
      have hpf : monoListLbOwn γkm.ch σ'.changes ⊢ putFact (GF := GF) γkm x.1
          ((kvR (GF := GF) isPut γkm.kv γkm.ch).B.step ((kvR (GF := GF) isPut γkm.kv γkm.ch).mi x)
            (linkv.absSt c.σ)).2.1 :=
        putFact_put γkm x hx c.σ σ' Hok.2.2.2.2.2.1 Hok.2.2.2.2.2.2 Hok.2.2.2.1 hk2 Hc.1
      iapply hpf
      iexact Hlb'
    · iintro %o - HK -
      imodintro
      iexact HK
  | false =>
    -- no answer will come: commit now as pending
    simp only [Bool.false_eq_true, ↓reduceIte]
    imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γkm γ x.1 K)) $$ Hlc HU with HU
    iunfold pendCtxH at Hinv
    iinv Hinv with Hi Hclose
    try (exact pendHCtxN_top)
    imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
    obtain ⟨s1, Hst, Hp1⟩ := (kvPendDec (GF := GF) isPut γkm.kv γkm.ch).pendOk_errW Hok.2.1
      Hok.2.2.2.1 x hw
    imod commitH_core γkm γ x.1 _ K (⊤ \ ↑pendHCtxN) eappH_top c.h c.s s1 Hok.1 Hst $$ HU Hv
      with ⟨Hv, %Hr1, HK⟩
    imod HK with HK
    imod ghost_map_insert c.nx (kvMi x) (Hok.2.1.fresh c.nx (Nat.le_refl _)) $$ Hm with ⟨Hm, Htok⟩
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ (c.h ++ [(boxIn x.1, (kvR (GF := GF) isPut γkm.kv γkm.ch).unk x)]) s1 c.σ
        (c.M.insert c.nx (kvMi x)) (c.nx + 1) c.rs
        ⟨Hr1, Hp1, Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1, Hok.2.2.2.2.2.2⟩
        c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp Hl
    imodintro
    iframe HK
    iapply pendH_fire γkm γ c.nx x hx $$ [] [] [Htok]
    · iunfold pendCtxH; iexact Hinv
    · iexact Hatt
    · unfold github_com.mit_pdos.etcd_grove.examples.lib.remote.pendTok; iexact Htok

/-! ### The cache's reads -/

/-- **A cache reader registers** its read of the input `x` at the revision `r` the cache will answer at
(three later credits: lintest's update's `▷`, the reader's invariant's and its entry's). It learns a lower
bound `l` of the KV's changes, the KV at revision `l.length`, and either `r` is below it (the cache cannot
answer at `r`: its answer is at or above `l.length`), or the reader is registered, with its handle (fired at
once if the KV is at `r`). -/
theorem pendH_register (γkm : client.KMNames) (γ : PendHNames) (x : VIn kvAll)
    (hrd : TSo.isWrite (kvMi x) = false) (r : Nat) (K : GoInterface → IProp GF) :
    ⊢ pendCtxH γkm γ -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗ ▷ linAUH γkm γ x.1 K ={⊤}=∗
      ∃ l : List (List mvcc.Change), monoListLbOwn γkm.ch l ∗
        (⌜r < l.length⌝ ∨ ∃ n γd γt, ⌜l.length ≤ r⌝ ∗ readerTok γkm γ n ⟨r, x, γd, γt⟩ K) := by
  iintro #Hinv Hlc1 Hlc2 Hlc3 HU
  imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γkm γ x.1 K)) $$ Hlc1 HU with HU
  imod dghostVar_alloc (GF := GF) (none : Option VOut) with ⟨%γd, Hd⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_top)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  ihave #Hlb := monoListLbOwn_get γkm.ch 1 c.σ.changes $$ Hch
  have hrv := Hok.2.2.2.2.2.1.rev
  rcases Nat.lt_trichotomy c.σ.rev r with hlt | heq | hgt
  · -- the KV is below `r`: registered, unfired
    have hs := dghostVar_split (GF := GF) γd (none : Option VOut) (DFrac.own (1 : Qp).half)
      (DFrac.own (1 : Qp).half)
    rw [DFrac.op_own, Qp.half_add_half] at hs
    ihave ⟨Hd1, Hd2⟩ := hs $$ Hd
    imod inv_alloc readHN _ (readerBody γkm γ ⟨r, x, γd, γt⟩ K) $$ [HU Hlc2 Hd1] with #HI
    · inext
      iunfold readerBody
      ileft
      iframe HU Hlc2 Hd1
    imod monoListAuthOwn_update_app [(⟨r, x, γd, γt⟩ : RRec)] $$ Hrs with ⟨Hrs, #Hrlb⟩
    ihave #Hidx := monoListIdxOwn_get c.rs.length (⟨r, x, γd, γt⟩ : RRec) (by simp) $$ Hrlb
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl Hlc3 Hd2] with -
    · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx (c.rs ++ [⟨r, x, γd, γt⟩]) Hok c.σ.changes c.σ.rev
        rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp
      iapply BigSepL.bigSepL_snoc.2
      iframe Hl
      inext
      iapply entry_unfired γkm γ c.σ.rev ⟨r, x, γd, γt⟩ K hlt hrd
      iframe Hlc3 Hd2
      iunfold readerInv
      iexact HI
    imodintro
    iexists c.σ.changes
    iframe Hlb
    iright
    iexists c.rs.length, γd, γt
    isplitr
    · ipureintro; omega
    iunfold readerTok
    iframe Hidx Htok
    iunfold readerInv
    iexact HI
  · -- the KV is at `r`: registered, fired now
    obtain ⟨s', Hst, Hok'⟩ := readStep (GF := GF) γkm.kv γkm.ch x hrd Hok.2.1 Hok.2.2.2.1
    imod commitH_core γkm γ x.1 _ K (⊤ \ ↑pendHCtxN) eappH_top c.h c.s s' Hok.1 Hst $$ HU Hv
      with ⟨Hv, %Hr', HK⟩
    imod HK with HK
    imod dghostVar_update (some (TSo.step (kvMi x) (linkv.absSt c.σ)).2) γd (none : Option VOut)
      $$ Hd with Hd
    imod dghostVar_persist γd 1 (some (TSo.step (kvMi x) (linkv.absSt c.σ)).2) $$ Hd with #Hd
    imod inv_alloc readHN _ (readerBody γkm γ ⟨r, x, γd, γt⟩ K) $$ [HK] with #HI
    · inext
      iunfold readerBody
      iright
      iexists (TSo.step (kvMi x) (linkv.absSt c.σ)).2, c.σ
      iframe Hd Hlb
      isplitr
      · ipureintro
        exact ⟨heq, Hok.2.2.2.2.2.1, Hok.2.2.1, Hok.2.2.2.1, rfl⟩
      ileft; iexact HK
    imod monoListAuthOwn_update_app [(⟨r, x, γd, γt⟩ : RRec)] $$ Hrs with ⟨Hrs, #Hrlb⟩
    ihave #Hidx := monoListIdxOwn_get c.rs.length (⟨r, x, γd, γt⟩ : RRec) (by simp) $$ Hrlb
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ _ s' c.σ c.M c.nx (c.rs ++ [⟨r, x, γd, γt⟩])
        ⟨Hr', Hok', Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1, Hok.2.2.2.2.2.2⟩
        c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp
      iapply BigSepL.bigSepL_snoc.2
      iframe Hl
      inext
      iapply entry_fired_intro γkm γ c.σ.rev ⟨r, x, γd, γt⟩ _ (by simp only; omega)
      iexact Hd
    imodintro
    iexists c.σ.changes
    iframe Hlb
    iright
    iexists c.rs.length, γd, γt
    isplitr
    · ipureintro; omega
    iunfold readerTok
    iframe Hidx Htok
    iunfold readerInv
    iexact HI
  · -- the KV is past `r`
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp Hl
    imodintro
    iexists c.σ.changes
    iframe Hlb
    ileft
    ipureintro; omega

/-- **A registered reader collects its answer** once the KV reached its target (a lower bound of `e.r`
changes or more), with a later credit: lintest's continuation at the output it fired with, the state it
fired at (its changes a lower bound) and `FiredOk`. -/
theorem pendH_collect (γkm : client.KMNames) (γ : PendHNames) (n : Nat) (e : RRec)
    (K : GoInterface → IProp GF) (l : List (List mvcc.Change)) (hl : e.r ≤ l.length) :
    ⊢ pendCtxH γkm γ -∗ readerTok γkm γ n e K -∗ monoListLbOwn γkm.ch l -∗ £ 1 ={⊤}=∗
      ∃ (o : VOut) (σr : KVState), K (boxOut o.1) ∗ monoListLbOwn γkm.ch σr.changes ∗
        ⌜FiredOk e σr o⌝ := by
  iintro #Hinv Ht #Hl Hlc
  iunfold readerTok at Ht
  icases Ht with ⟨#Hidx, #HI, Htok⟩
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_top)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hlist⟩
  ihave %Hn := mono_list_auth_idx_lookup γ.r 1 c.rs n e $$ Hrs Hidx
  ihave %Hpre := mono_list_auth_lb_valid γkm.ch 1 c.σ.changes l $$ Hch Hl
  have hge : ¬ c.σ.rev < e.r := by
    have h1 := Hpre.2.length_le
    have h2 := Hok.2.2.2.2.2.1.rev
    omega
  have hset : c.rs.set n e = c.rs := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 Hn
    subst he
    simp
  ihave ⟨He, Hrest⟩ := (BigSepL.bigSepL_lookup_acc
    (Φ := fun _ e' => iprop(▷ readerEntry (GF := GF) γkm γ c.σ.rev e')) Hn).1 $$ Hlist
  imod entry_fired γkm γ c.σ.rev e hge $$ He with ⟨He, %o0, #Hd0⟩
  ihave Hlist := Hrest $$ %e He
  have hconv : ([∗list] k ↦ e' ∈ c.rs.set n e, iprop(▷ readerEntry (GF := GF) γkm γ c.σ.rev e')) ⊢
      [∗list] e' ∈ c.rs, ▷ readerEntry γkm γ c.σ.rev e' := by
    rw [hset]
  ihave Hlist := hconv $$ Hlist
  iunfold readerInv at HI
  iinv HI with Hc Hclose2
  try (exact readHN_top)
  iunfold readerBody at Hc
  icases Hc with (⟨-, -, >Hd'⟩ | Hc)
  · icases dghostVar_agree e.d (none : Option VOut) (DFrac.own (1 : Qp).half) (some o0)
      DFrac.discard $$ Hd' Hd0 with %hc
    cases hc
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o, Hc⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%σr, Hc⟩
  icases Hc with ⟨>#Hd, >#Hlbr, >%Hf, HK⟩
  icases HK with (HK | >Htok')
  · imod (lc_fupd_elim_later (E := (⊤ \ ↑pendHCtxN) \ ↑readHN) (P := K (boxOut o.1))) $$ Hlc HK
      with HK
    imod Hclose2 $$ [Htok] with -
    · inext
      iunfold readerBody
      iright
      iexists o, σr
      iframe Hd Hlbr
      isplitr
      · ipureintro; exact Hf
      iright; iexact Htok
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hlist] with -
    · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp Hlist
    imodintro
    iexists o, σr
    iframe HK Hlbr
    ipureintro; exact Hf
  · iexfalso
    iapply token_exclusive e.t $$ Htok Htok'

/-- **The cache client's read update** (persistent; `client.km_read_au` at this invariant): fired at the
KV's state, it learns that the client saw it, after `l0`. -/
theorem pendH_readAu (γkm : client.KMNames) (γ : PendHNames) (l0 : List (List mvcc.Change)) :
    pendCtxH (GF := GF) γkm γ ∗ monoListLbOwn γkm.ch l0 ⊢ kvReadAu γkm.kv (client.kmSeenQ γkm l0) := by
  iintro ⟨#Hinv, #Hl0⟩
  unfold kvReadAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_kv)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  ihave %Hp0 := mono_list_auth_lb_valid γkm.ch 1 c.σ.changes l0 $$ Hch Hl0
  ihave #Hlb := monoListLbOwn_get γkm.ch 1 c.σ.changes $$ Hch
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists c.σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp Hl
    imodintro
    iempintro
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp Hl
    imodintro
    imodintro
    unfold client.kmSeenQ
    iframe Hlb
    ipureintro; exact Hp0.2

/-- **The plan of the changes a lower bound shows**: each is the put of an attempted Put input. -/
theorem pendH_log_plan (γkm : client.KMNames) (γ : PendHNames) (l : List (List mvcc.Change))
    (E : CoPset) (hE : ↑pendHCtxN ⊆ E) :
    ⊢ pendCtxH (GF := GF) γkm γ -∗ monoListLbOwn γkm.ch l ={E}=∗ planOk γ l := by
  iintro #Hinv #Hl
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact hE)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hlist⟩
  ihave %Hpre := mono_list_auth_lb_valid γkm.ch 1 c.σ.changes l $$ Hch Hl
  ihave #Hp' := planOk_prefix γ Hpre.2 $$ Hp
  imod Hclose $$ [Hv Hσ Hch Hm Hrs Hlist] with -
  · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
    iframe Hv Hσ Hch Hm Hrs Hp Hlist
  imodintro
  iexact Hp'

end laws

section slotsG
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### The slots -/

/-- The slots' tokens, made from a map with none of them. -/
theorem slots_insert (γt : GName) : ∀ (L : List (Nat × Nat)) (T : GMap (Nat × Nat) Bool),
    L.Nodup → (∀ k ∈ L, T !! k = none) → (∀ k b, T !! k = some b → b = false) →
    ⊢ ghostMapAuth (GF := GF) γt 1 T ==∗ ∃ T' : GMap (Nat × Nat) Bool, ghostMapAuth γt 1 T' ∗
      ⌜(∀ k b, T' !! k = some b → b = false) ∧ (∀ k, T' !! k ≠ none → T !! k ≠ none ∨ k ∈ L)⌝ ∗
      [∗list] k ∈ L, ghostMapElem γt k (DFrac.own 1) false
  | [], T, _, _, hT => by
    iintro H
    imodintro
    iexists T
    iframe H
    isplitr
    · ipureintro; exact ⟨hT, fun k h => Or.inl h⟩
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | k :: L, T, hnd, hfr, hT => by
    iintro H
    imod ghost_map_insert k false (hfr k List.mem_cons_self) $$ H with ⟨H, Hk⟩
    have hnd' := (List.nodup_cons.1 hnd)
    imod slots_insert γt L (T.insert k false) hnd'.2
      (fun k' hk' => by
        have hne : k ≠ k' := fun h => hnd'.1 (h ▸ hk')
        rw [GMap.lookup_insert_ne _ _ hne]
        exact hfr k' (List.mem_cons_of_mem _ hk'))
      (fun k' b hb => by
        by_cases hne : k = k'
        · subst hne; rw [GMap.lookup_insert] at hb; cases hb; rfl
        · rw [GMap.lookup_insert_ne _ _ hne] at hb; exact hT k' b hb) $$ H
      with ⟨%T', H, %HT', Hl⟩
    imodintro
    iexists T'
    iframe H
    isplitr
    · ipureintro
      refine ⟨HT'.1, fun k' hk' => ?_⟩
      rcases HT'.2 k' hk' with h | h
      · by_cases hne : k = k'
        · exact Or.inr (hne ▸ List.mem_cons_self)
        · rw [GMap.lookup_insert_ne _ _ hne] at h; exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · iapply BigSepL.bigSepL_cons.2
      iframe Hk Hl

/-- **A slot's attempt** (see the file header): its token becomes used by `x`, and `x` is attempted. -/
theorem pendH_attempt (γ : PendHNames) (L : List (Nat × Nat)) (c j : Nat) (x : Input) (E : CoPset)
    (hE : ↑slotsN ⊆ E) :
    ⊢ slotsCtx (GF := GF) γ L -∗ slotTok γ c j ={E}=∗ slotUsed γ c j x ∗ attempted γ x := by
  iintro #Hs Htok
  iunfold slotsCtx at Hs
  iinv Hs with >Hi Hclose
  try (exact hE)
  iunfold slotsBody at Hi
  icases Hi with ⟨%T, %A, HT, HA, %Hinv⟩
  iunfold slotTok at Htok
  icases ghost_map_lookup $$ HT Htok with %hT
  have hA := Hinv.1 _ hT
  imod ghost_map_update true $$ HT Htok with ⟨HT, Htok⟩
  imod ghost_map_insert_persist (c, j) x hA $$ HA with ⟨HA, #Hx⟩
  imod Hclose $$ [HT HA] with -
  · inext
    iunfold slotsBody
    iexists _, _
    iframe HT HA
    ipureintro
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hne : (c, j) = k
      · subst hne; rw [GMap.lookup_insert] at hk; cases hk
      · rw [GMap.lookup_insert_ne _ _ hne] at hk ⊢; exact Hinv.1 k hk
    · by_cases hne : (c, j) = k
      · subst hne; rw [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hne] at hk ⊢; exact Hinv.2.1 k hk
    · by_cases hne : (c, j) = k
      · subst hne; exact Hinv.2.2 _ (by rw [hT]; simp)
      · rw [GMap.lookup_insert_ne _ _ hne] at hk; exact Hinv.2.2 k hk
  imodintro
  iunfold slotUsed
  iunfold attempted
  iunfold attemptedAt
  iframe Htok Hx
  try (iexists c, j)
  try iexact Hx

/-- Two attempts at one slot are of one input. -/
theorem attemptedAt_agree (γ : PendHNames) (c j : Nat) (x y : Input) :
    ⊢ attemptedAt (GF := GF) γ c j x -∗ attemptedAt γ c j y -∗ ⌜x = y⌝ := by
  iintro Hx Hy
  iunfold attemptedAt at Hx Hy
  iapply ghostMapElem_agree $$ Hx Hy

/-- A used slot is used once. -/
theorem slotUsed_excl (γ : PendHNames) (c j : Nat) (x y : Input) :
    ⊢ slotUsed (GF := GF) γ c j x -∗ slotUsed γ c j y -∗ False := by
  iintro Hx Hy
  iunfold slotUsed at Hx Hy
  icases Hx with ⟨Hx, -⟩
  icases Hy with ⟨Hy, -⟩
  icases ghostMapElem_ne γ.t (c, j) (c, j) (DFrac.own 1) true true $$ Hx Hy with %h
  try exact absurd rfl h

/-- An attempted slot is one of the slots. -/
theorem attemptedAt_mem (γ : PendHNames) (L : List (Nat × Nat)) (c j : Nat) (x : Input) (E : CoPset)
    (hE : ↑slotsN ⊆ E) :
    ⊢ slotsCtx (GF := GF) γ L -∗ attemptedAt γ c j x ={E}=∗ ⌜(c, j) ∈ L⌝ := by
  iintro #Hs #Hx
  iunfold slotsCtx at Hs
  iinv Hs with >Hi Hclose
  try (exact hE)
  iunfold slotsBody at Hi
  icases Hi with ⟨%T, %A, HT, HA, %Hinv⟩
  iunfold attemptedAt at Hx
  icases ghost_map_lookup $$ HA Hx with %hA
  have hT := Hinv.2.1 (c, j) (by rw [hA]; simp)
  imod Hclose $$ [HT HA] with -
  · inext
    iunfold slotsBody
    iexists T, A
    iframe HT HA
    ipureintro; exact Hinv
  imodintro
  ipureintro
  exact Hinv.2.2 _ (by rw [hT]; simp)

/-! ### The start -/

/-- **The invariant at the workload's start** (see the file header): from the far side's state at the
model's start (`kvSys_boot`'s, with its lower bound of the boot's changes) and the slots `L`, the
invariant, lintest's `libState` at the model's start, the slots' invariant and their tokens. -/
theorem pendH_alloc (γkm : client.KMNames) (L : List (Nat × Nat)) (hL : L.Nodup) :
    ⊢ (kvR (GF := GF) isPut γkm.kv γkm.ch).sysState TSo.init -∗ monoListLbOwn γkm.ch ([[]] : List (List mvcc.Change)) ={⊤}=∗
      ∃ γ : PendHNames, pendCtxH γkm γ ∗ pendLibH γkm γ MH.init ∗ slotsCtx γ L ∗
        [∗list] k ∈ L, slotTok γ k.1 k.2 := by
  iintro Hs #Hlb
  icases sysOut γkm _ _ $$ [Hs] with ⟨%σ0, Hσ, Hch, %Hf⟩
  · iframe Hs Hlb
  obtain ⟨hg, habs, hk, hcg, hb, hpre⟩ := Hf
  have hrev : σ0.rev = 1 := by
    have := congrArg linkv.MSt.rev habs
    exact this
  have hch : σ0.changes = [[]] := by
    have hl : σ0.changes.length = 1 := by rw [← hb.rev]; exact hrev
    exact (hpre.eq_of_length (by rw [hl]; rfl)).symm
  have hinit : MH.init = linkv.pInit TSo := rfl
  have Hok : HOk ⟨[], MH.init, σ0, ∅, 0, []⟩ := by
    refine ⟨rfl, ?_, hg, by show kvGood (linkv.absSt σ0); rw [habs]; exact hk, hcg, hb,
      show 1 ≤ σ0.rev by omega⟩
    show PendOkH MH.init (linkv.absSt σ0) ∅ 0
    rw [hinit, habs]
    exact pendOk_init
  imod ghostVar_alloc (GF := GF) ([] : List OpV) with ⟨%γs, Hv⟩
  icases (ghostVar_split_half γs 1 ([] : List OpV)).mp $$ Hv with ⟨Hv1, Hv2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := MI) with ⟨%γp, Hm⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List RRec)) with ⟨%γr, Hrs, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat) (V := Bool) with ⟨%γt, HT⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat) (V := Input) with ⟨%γa, HA⟩
  imod slots_insert γt L ∅ hL (fun _ _ => rfl) (fun k b h => by cases h) $$ HT
    with ⟨%T, HT, %HT, Htoks⟩
  ihave #Hp := planOk_boot (GF := GF) ⟨⟨γs, γp⟩, γr, γt, γa⟩
  imod inv_alloc pendHCtxN ⊤ (pendBodyH γkm ⟨⟨γs, γp⟩, γr, γt, γa⟩) $$ [Hv1 Hσ Hch Hm Hrs] with #Hinv
  · iapply bodyH_close γkm ⟨⟨γs, γp⟩, γr, γt, γa⟩ [] MH.init σ0 ∅ 0 [] Hok [[]] σ0.rev hch.symm rfl
    iframe Hv1 Hσ Hch Hm Hrs Hp
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod inv_alloc slotsN ⊤ (slotsBody (GF := GF) ⟨⟨γs, γp⟩, γr, γt, γa⟩ L) $$ [HT HA] with #Hslots
  · inext
    iunfold slotsBody
    iexists T, ∅
    iframe HT HA
    ipureintro
    refine ⟨fun _ _ => rfl, fun k hk => absurd rfl hk, fun k hk => ?_⟩
    rcases HT.2 k hk with h | h
    · exact absurd rfl h
    · exact h
  imodintro
  iexists ⟨⟨γs, γp⟩, γr, γt, γa⟩
  iunfold pendCtxH
  iunfold slotsCtx
  iframe Hinv Hslots
  isplitl [Hv2]
  · iunfold pendLibH
    unfold pendLib
    iexists []
    iframe Hv2
    ipureintro; rfl
  · iunfold slotTok
    iexact Htoks

end slotsG

end etcd_dist_client
end EtcdGrove
end Perennial
