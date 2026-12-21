/- Lean-first (no Rocq counterpart).

# The cache workload's pending writes, with helping (cachelin step 2; kvscw-cache3, #84, 2026-12-06)

A cache-local copy of remote's pending-writes invariant (`Net/Proof/.../lib/remote/Pend.lean`) for the
cache workload (`examples/etcd/dist/client/watch.go`, `RunCache`), over txnwork's model family `txnFam`
(decodings `InM × Ans OutM`, stepped by `tSeq`). Its writers' Puts go to the cluster's KV through
`remote.Do`, at the store `cacheR γkm` (`kvR cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop`, `CacheStore.lean`).
Its readers' Gets go through the watch cache. A cache read answers at a revision `r` (known by a prophecy)
and linearizes when the KV reaches `r`, so the commit of the write that makes revision `r` fires ("helps")
the readers registered at `r`.

- **The invariant** `pendCtxH γkm γ` (at `pendHCtxN`) is remote's `pendBody` with the store fixed to
  `cacheR γkm` and its state unfolded: the KV state `σ`, `etcdKV`, the change list's authority (`cacheT`'s).
  With it come the facts `HOk` (lintest's state `run`s from the history, `PendOk` as remote's at the store's
  state `gstOf σ`, the store's facts of `σ`), the plan `planOk` (every change is the put of an attempted
  writer's input), and the reader registry (a mono list of `RRec`s at `γ.r`, each with its `readerEntry`).
- **A reader** (`RRec`: target `r`, model input `x`, a status variable `d`, a collection token `t`) has its
  own invariant `readerInv` (at `readHN`). Until the reader fires, it holds lintest's update (`linAU`) and a
  credit; after, the model's output `o` at the state `σr` it fired at (`FiredOk`), and the continuation at
  the decoding `(x, ok o)` (or the token). The reader's entry in the registry depends on the KV's revision.
  Below `r`, it holds a credit, the reader's invariant and half the status (`none`). From `r` on, it holds
  the status `some o`, persistently. So every reader still unfired has its target above the KV's revision,
  and fires exactly when the KV's revision reaches its target (`fireAll`, at each write's commit).
- **The write's step**: the far side's state after a Put's commit has the state before's changes with the
  put's one change (`putPins`: the change list only grows, every revision is empty or one put, and the
  store `gstOf` tells the put); after an abort, the state's changes are unchanged (`abortPins`).
- **A write's choice** (`pendH_choice`, remote's `pend_choice`): the far side answers after its commit
  (`ansFor`), so the commit chooses the answer, the one `Do`'s prophesied bytes `bs` decode to, if it is
  valid at the commit's state, and otherwise commits the unknown output as a pending write that takes
  effect at once; a commit invariant at `writeHN` keeps the continuation until `Do` returns.
- **The attempts**: slots `(c, j)` (`slotTok`, exclusive, from `pendH_alloc`). `pendH_attempt` turns a
  slot's token into `slotUsed c j m` (exclusive) and the persistent `attempted γ m` (`slotsCtx`, at
  `slotsN`), for a model input `m`.

The exported lemmas are `pendH_alloc`, `pendH_attempt`, `pendH_choice`/`pendH_fire` (writes),
`pendH_register`/`pendH_collect` (cache reads), `pendH_readAu` (the cache client's read update) and
`pendH_log_plan` (the plan of the changes a lower bound shows).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheStore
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
open Classical

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- lintest's decodings (txnwork's family's). -/
abbrev DH := InM × linkv.Ans OutM

/-- **A registered reader**: its target revision `r`, its model input `x`, its status variable `d` and its
collection token `t`. -/
structure RRec where
  r : Nat
  x : InM
  d : GName
  t : GName

instance RRec.countable : Pos.Countable RRec :=
  .ofInjective (fun e : RRec => Pos.Countable.encode (e.r, e.x, e.d, e.t))
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; rfl)

/-- remote's pending-writes relation at the base store `kvB`. -/
abbrev PendOkH := github_com.mit_pdos.etcd_grove.examples.lib.remote.PendOk kvB

/-- **A reader's input**: a read of the model, whose output at every state is an answer `outEqualL`
accepts against itself. -/
def RdIn (x : InM) : Prop :=
  isWriteK x = false ∧ ∀ st, outEqualL x (mrunL x st).2.2 (mrunL x st).2.1 (mrunL x st).2.1 = true

/-- A reader's range of one workload key is a reader's input. -/
theorem rdIn_cacheRange {k : GoString} (hk : k ∈ wksL) : RdIn (cacheRangeM k) := by
  have e : (cacheRangeM k).kind = W64 0 := rfl
  have hw := genIn_workIn _ (genIn_cacheRange hk)
  refine ⟨?_, fun st => ?_⟩
  · unfold isWriteK
    simp [hw, e]
  · unfold outEqualL rangeMatchL mrunL
    simp [cacheRangeM, zOut, tgtCmpL_self]

/-- **What a fired reader learns**: the state `σr` it fired at has its target revision and the store's
facts, and its output `o` is the model's there. -/
def FiredOk (e : RRec) (σr : KVState) (o : OutM) : Prop :=
  σr.rev = e.r ∧ BootForm σr ∧ kvGood (gstOf σr) ∧ o = (mrunL e.x (gstOf σr)).2.1

/-- **A reader's step**: the model steps with the reader's output, the state unchanged. -/
theorem readStepH {x : InM} (hx : RdIn x) {s : linkv.PSet GSt InM} {st : GSt} {M : GMap Nat InM}
    {nx : Nat} (H : PendOkH s st M nx) :
    ∃ s', tSeq.step s (x, .ok (mrunL x st).2.1) = some s' ∧ PendOkH s' st M nx := by
  obtain ⟨c, hc, hst, hp⟩ := H.cfg
  subst hst
  obtain ⟨S', h1, h2, h3⟩ := tSeq_of_step hc (TStep.ok c x _ (hx.2 c.st))
  refine ⟨S', h1, h3, H.fresh, ⟨_, h2, ?_, hp⟩⟩
  exact mrunL_read x c.st hx.1

/-- Two lists of key-values with the same entries have the same model store. -/
theorem absM_entOf : ∀ (s1 s2 : List EtcdKv), s1.map entOf = s2.map entOf → linkv.absM s1 = linkv.absM s2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: s1, b :: s2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hab, hs⟩ := h
    have ih := absM_entOf s1 s2 hs
    have hk : a.key = b.key := congrArg entry.key' hab
    have hr := congrArg entry.r' hab
    have hv : linkv.absVR a = linkv.absVR b := by
      simp only [entOf, kvOfE] at hr
      have h1 := congrArg VR.Val' hr
      have h2 := congrArg VR.Mod' hr
      have h3 := congrArg VR.Ver' hr
      simp only at h1 h2 h3
      simp only [linkv.absVR]
      rw [h1, h2, h3]
    funext k
    have ihk := congrFun ih k
    simp only [linkv.absM, mvcc.findKey, List.find?_cons] at ihk ⊢
    rw [hk]
    split
    · simp [hv]
    · exact ihk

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

/-- A state of the pinned fields one revision after another: its key-values are the other's with its
last revision's changes. -/
theorem kvs_snoc (σ τ : KVState) (hb : BootForm σ) (hbτ : BootForm τ) (cs : List mvcc.Change)
    (h : τ.changes = σ.changes ++ [cs]) :
    τ.kvs = mvcc.applyChanges (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs cs := by
  rw [KVState.kvs_eq τ, KVState.kvs_eq σ, h, hbτ.1, hbτ.2, hb.1, hb.2, runFrom_append, hb.rev]
  simp only [Nat.zero_add]

/-- A revision below `2 ^ 64` is told by its `w64`. -/
theorem rev_of_w64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W64 (a : Int) = W64 (b : Int)) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [W64, BitVec.toNat_ofInt] at this
  omega

/-- **A writer's commit at the cache's store** (see the file header): the far side's state after it has the
state before's changes with the put's one change. -/
theorem putPins (x : InM) (hx : cacheG x) (hgen : GenIn x) (σ σ' : KVState) (hb : BootForm σ)
    (hc : ChangesPut σ) (hr : σ.rev < 2 ^ 63) (hb' : BootForm σ') (hc' : ChangesPut σ')
    (hr' : σ'.rev < 2 ^ 63) (hp : σ.changes <+: σ'.changes) (habs : gstOf σ' = (mrunL x (gstOf σ)).1) :
    σ'.changes = σ.changes ++ [[mvcc.Change.put x.key x.val (W64 0)]] ∧ σ'.rev = σ.rev + 1 := by
  obtain ⟨hch'', hb'', -⟩ := cache_step x hx σ hb hc
  have hg'' : gstOf (srvStep x σ) = (mrunL x (gstOf σ)).1 := by
    rw [srvStep_put x hx.1, mrunL_putIn_kind _ _ hx.1, mrunL_putIn σ _ _ _ _ (genIn_put x hgen hx.1).1]
  have hrev'' : (srvStep x σ).rev = σ.rev + 1 := by
    rw [hb''.rev, hb.rev, hch'', List.length_append, List.length_singleton]
  have hrev : σ'.rev = σ.rev + 1 := by
    have h1 := congrArg GSt.rev (habs.trans hg''.symm)
    simp only [gstOf, hrev''] at h1
    exact rev_of_w64 (by omega) (by omega) h1
  have hl : σ'.changes.length = σ.changes.length + 1 := by
    rw [← hb.rev, ← hb'.rev]; exact hrev
  obtain ⟨t, ht⟩ := hp
  have htl : t.length = 1 := by
    rw [← ht, List.length_append] at hl; omega
  obtain ⟨cs, rfl⟩ : ∃ cs, t = [cs] := by
    match t, htl with
    | [cs], _ => exact ⟨cs, rfl⟩
  have hi : σ.changes.length < σ'.changes.length := by omega
  have hcs : σ'.changes[σ.changes.length] = cs := by simp [← ht]
  have hk' := kvs_snoc σ σ' hb hb' cs ht.symm
  have hk'' := kvs_snoc σ (srvStep x σ) hb hb'' _ hch''
  have habsM : linkv.absM σ'.kvs = linkv.absM (srvStep x σ).kvs :=
    absM_entOf _ _ (congrArg GSt.kvs (habs.trans hg''.symm))
  have hput : ∀ k v, linkv.absM (mvcc.applyChanges (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
      [mvcc.Change.put k v (W64 0)]) = (linkv.absM σ.kvs).put (σ.rev + 1) k v := by
    intro k v
    show linkv.absM (putKv (W64 ((σ.rev + 1 : Nat) : Int)) k v (W64 0) σ.kvs) = _
    exact linkv.absM_putKv σ.kvs (KVState.kvs_sorted σ) (σ.rev + 1) k v
  rw [hk', hk'', hput] at habsM
  refine ⟨?_, hrev⟩
  rcases hc' _ hi with h0 | ⟨k', v', h1⟩
  · exfalso
    rw [hcs] at h0
    subst h0
    exact mstore_put_ne _ _ _ _ habsM.symm
  · rw [hcs] at h1
    subst h1
    rw [hput] at habsM
    obtain ⟨rfl, rfl⟩ := mstore_put_inj _ _ x.key k' x.val v' habsM
    rw [← ht]

/-- **An abort at the cache's store**: the far side's state, at the same store, has the same changes. -/
theorem abortPins (σ σ' : KVState) (hb : BootForm σ) (hr : σ.rev < 2 ^ 63) (hb' : BootForm σ')
    (hr' : σ'.rev < 2 ^ 63) (hp : σ.changes <+: σ'.changes) (habs : gstOf σ' = gstOf σ) :
    σ'.changes = σ.changes ∧ σ'.rev = σ.rev := by
  have hrev : σ'.rev = σ.rev := by
    have h1 := congrArg GSt.rev habs
    simp only [gstOf] at h1
    exact rev_of_w64 (by omega) (by omega) h1
  refine ⟨?_, hrev⟩
  rw [hb.rev, hb'.rev] at hrev
  exact (hp.eq_of_length hrev.symm).symm

/-- A writer's answer, valid at a state, has the next revision. -/
theorem putAns_rev (x : InM) (hx : cacheG x) (st : GSt) (o : OutM)
    (h : outEqualL x (mrunL x st).2.2 o (mrunL x st).2.1 = true) : o.rev = st.rev + W64 1 := by
  have hm : mrunL x st = (⟨putIgnL st.kvs (st.rev + W64 1) x.key x.val x.ign, st.rev + W64 1⟩,
      { zOut with rev := st.rev + W64 1, prev := prevOfL x st.kvs [] }, []) := by
    unfold mrunL; simp [hx.1, hx.2]
  rw [hm] at h
  unfold outEqualL at h
  simp only [zOut] at h
  split at h
  · cases h
  split at h
  · rename_i h1 h2; exact absurd h2 (by simp_all)
  split at h
  · cases h
  · rename_i h1 h2 h3; simpa using h3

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

end pure

/-! ## Namespaces -/

section masks
variable [GooseExts]

def pendHN : Namespace := nroot.@"cachePend"
def pendHCtxN : Namespace := pendHN.@"ctx"
def readHN : Namespace := pendHN.@"read"
def writeHN : Namespace := pendHN.@"write"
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

/-- ... and the writes' commit invariants. -/
theorem writeHN_sub : (↑writeHN : CoPset) ⊆ (⊤ \ kvEop) \ ↑pendHCtxN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨pendHN_mask p (nclose_subseteq pendHN "write" p hp), fun h' =>
    (mask_ndot_ne' pendHN "write" "ctx" (by decide) p hp |> (Std.LawfulSet.mem_diff).1).2 h'⟩

theorem writeHN_top : (↑writeHN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The readers' invariants, with a write's commit invariant open. -/
theorem readHN_subW : (↑readHN : CoPset) ⊆ ((⊤ \ kvEop) \ ↑pendHCtxN) \ ↑writeHN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨readHN_sub p hp, fun h' =>
    (mask_ndot_ne' pendHN "read" "write" (by decide) p hp |> (Std.LawfulSet.mem_diff).1).2 h'⟩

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

/-- ... and outside the writes' commit invariants. -/
theorem eappH_subW : ⊤ \ EappH ⊆ ((⊤ \ kvEop) \ ↑pendHCtxN) \ ↑writeHN := by
  intro p hp
  have h1 := eappH_sub p hp
  rw [Std.LawfulSet.mem_diff] at hp ⊢
  rw [EappH, Std.LawfulSet.mem_union, not_or] at hp
  exact ⟨h1, fun h => hp.2.2 (nclose_subseteq pendHN "write" p h)⟩

theorem eappH_subWR : ⊤ \ EappH ⊆ (((⊤ \ kvEop) \ ↑pendHCtxN) \ ↑writeHN) \ ↑readHN := by
  intro p hp
  have h1 := eappH_subW p hp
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
  h : List DH
  s : linkv.PSet GSt InM
  σ : KVState
  M : GMap Nat InM
  nx : Nat
  rs : List RRec

end masks

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- lintest's linearization point (remote's `linAU` at txnwork's family, as the global ghost state sees
it, `txnFamG`, and at the cache's mask). -/
abbrev linAUH (γ : PendHNames) (K : DH → IProp GF) : IProp GF :=
  linAU (txnFamG (GF := GF)) γ.pn EappH K

/-- lintest's `libState` (remote's `pendLib` at `txnFamG`). -/
abbrev pendLibH (γ : PendHNames) (s : linkv.PSet GSt InM) : IProp GF :=
  pendLib (txnFamG (GF := GF)) γ.pn s

/-- **A reader's invariant's contents** (see the file header). -/
def readerBody (γkm : client.KMNames) (γ : PendHNames) (e : RRec) (K : DH → IProp GF) : IProp GF :=
  iprop((linAUH γ K ∗ £ 1 ∗ dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option OutM)) ∨
    (∃ (o : OutM) (σr : KVState), dghostVar e.d DFrac.discard (some o) ∗
      monoListLbOwn γkm.ch σr.changes ∗ ⌜FiredOk e σr o⌝ ∗ (K (e.x, .ok o) ∨ token e.t)))

/-- **A reader's invariant** (persistent). -/
def readerInv (γkm : client.KMNames) (γ : PendHNames) (e : RRec) (K : DH → IProp GF) : IProp GF :=
  inv readHN (readerBody γkm γ e K)

instance readerInv_persistent γkm γ e K : Persistent (readerInv (GF := GF) γkm γ e K) := by
  unfold readerInv; infer_instance

/-- **A reader's entry in the registry** when the KV is at revision `rv` (see the file header). -/
def readerEntry (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec) : IProp GF :=
  if rv < e.r then
    iprop(£ 1 ∗ (∃ K, readerInv γkm γ e K) ∗
      dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option OutM) ∗ ⌜RdIn e.x⌝)
  else iprop(∃ o : OutM, dghostVar e.d DFrac.discard (some o))

/-- **The model input `m` was attempted in the slot `(c, j)`** (persistent). -/
def attemptedAt (γ : PendHNames) (c j : Nat) (m : InM) : IProp GF :=
  ghostMapElem (K := Nat × Nat) (V := InM) γ.a (c, j) DFrac.discard m

/-- **The model input `m` was attempted** (persistent). -/
def attempted (γ : PendHNames) (m : InM) : IProp GF := iprop(∃ c j, attemptedAt γ c j m)

instance attemptedAt_persistent γ c j m : Persistent (attemptedAt (GF := GF) γ c j m) := by
  unfold attemptedAt; infer_instance

instance attempted_persistent γ m : Persistent (attempted (GF := GF) γ m) := by
  unfold attempted; infer_instance

/-- **A writer's Put of `k ↦ v` was attempted** (persistent). -/
def attemptedPut (γ : PendHNames) (k v : GoString) : IProp GF :=
  iprop(∃ m : InM, ⌜cacheG m ∧ m.key = k ∧ m.val = v⌝ ∗ attempted γ m)

instance attemptedPut_persistent γ k v : Persistent (attemptedPut (GF := GF) γ k v) := by
  unfold attemptedPut; infer_instance

/-- **The slot `(c, j)`, unused** (exclusive). -/
def slotTok (γ : PendHNames) (c j : Nat) : IProp GF :=
  ghostMapElem (K := Nat × Nat) (V := Bool) γ.t (c, j) (DFrac.own 1) false

/-- **The slot `(c, j)`, used by the model input `m`** (exclusive). -/
def slotUsed (γ : PendHNames) (c j : Nat) (m : InM) : IProp GF :=
  iprop(ghostMapElem (K := Nat × Nat) (V := Bool) γ.t (c, j) (DFrac.own 1) true ∗ attemptedAt γ c j m)

/-- The slots' invariant's contents: the slots `L`, each unused or used, the attempts at the used ones. -/
def slotsBody (γ : PendHNames) (L : List (Nat × Nat)) : IProp GF :=
  iprop(∃ (T : GMap (Nat × Nat) Bool) (A : GMap (Nat × Nat) InM), ghostMapAuth γ.t 1 T ∗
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
of `chs` is the put (lease `0`) of an attempted writer's input (persistent). -/
def planOk (γ : PendHNames) (chs : List (List mvcc.Change)) : IProp GF :=
  iprop(⌜PlanShape chs⌝ ∗ [∗list] cs ∈ chs, [∗list] c ∈ cs,
    ∃ k v, ⌜c = mvcc.Change.put k v (W64 0)⌝ ∗ attemptedPut γ k v)

instance planOk_persistent γ chs : Persistent (planOk (GF := GF) γ chs) := by
  unfold planOk; infer_instance

instance planOk_timeless γ chs : Timeless (planOk (GF := GF) γ chs) := by
  unfold planOk attemptedPut attempted attemptedAt; infer_instance

/-- **The invariant's facts** (see the file header). -/
def HOk (c : HSt) : Prop :=
  run tSeq tSeq.init c.h = some c.s ∧ PendOkH c.s (gstOf c.σ) c.M c.nx ∧ kvGood (gstOf c.σ) ∧
    ChangesPut c.σ ∧ BootForm c.σ ∧ c.σ.rev < 2 ^ 63 ∧ 1 ≤ c.σ.rev ∧ (c.σ.leases = [] ∧ leaseZ c.σ.kvs)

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
def readerTok (γkm : client.KMNames) (γ : PendHNames) (n : Nat) (e : RRec) (K : DH → IProp GF) :
    IProp GF :=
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
theorem bodyH_close (γkm : client.KMNames) (γ : PendHNames) (h : List DH) (s : linkv.PSet GSt InM)
    (σ : KVState) (M : GMap Nat InM) (nx : Nat) (rs : List RRec) (Hok : HOk ⟨h, s, σ, M, nx, rs⟩)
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
    (K : DH → IProp GF) (h : rv < e.r) (hrd : RdIn e.x) :
    £ 1 ∗ readerInv γkm γ e K ∗ dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option OutM) ⊢
      readerEntry γkm γ rv e := by
  simp only [readerEntry, h, ↓reduceIte]
  iintro ⟨Hlc, #HI, Hd⟩
  iframe Hlc Hd
  isplitl []
  · iexists K; iexact HI
  · ipureintro; exact hrd

/-- A fired entry. -/
theorem entry_fired_intro (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec) (o : OutM)
    (h : ¬ rv < e.r) :
    dghostVar e.d DFrac.discard (some o) ⊢ readerEntry (GF := GF) γkm γ rv e := by
  simp only [readerEntry, h, ↓reduceIte]
  iintro #Hd
  iexists o; iexact Hd

/-- A fired entry's status, kept. -/
theorem entry_fired (γkm : client.KMNames) (γ : PendHNames) (rv : Nat) (e : RRec) (h : ¬ rv < e.r) :
    ▷ readerEntry (GF := GF) γkm γ rv e ⊢
      ◇ (▷ readerEntry γkm γ rv e ∗ ∃ o : OutM, dghostVar e.d DFrac.discard (some o)) := by
  simp only [readerEntry, h, ↓reduceIte]
  iintro H
  imod (later_exists_except0 (PROP := IProp GF)) $$ H with ⟨%o, >#Hd⟩
  imodintro
  isplitl []
  · inext; iexists o; iexact Hd
  · iexists o; iexact Hd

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

/-- A plan extended by an attempted writer's change. -/
theorem planOk_snoc (γ : PendHNames) (chs : List (List mvcc.Change)) (m : InM) (hm : cacheG m)
    (hne : chs ≠ []) :
    planOk (GF := GF) γ chs ∗ attempted γ m ⊢
      planOk γ (chs ++ [[mvcc.Change.put m.key m.val (W64 0)]]) := by
  unfold planOk
  iintro ⟨⟨%Hs, #Hp⟩, #Ha⟩
  isplitr
  · ipureintro; exact Hs.snoc hne _
  iapply BigSepL.bigSepL_snoc.2
  iframe Hp
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iexists m.key, m.val
    isplitr
    · ipureintro; rfl
    · iunfold attemptedPut
      iexists m
      iframe Ha
      ipureintro; exact ⟨hm, rfl, rfl⟩
  · iapply BigSepL.bigSepL_nil.2; iempintro

/-! ### Committing lintest's updates -/

/-- lintest's history variable, at `txnFamG`'s decodings (the same type, `DH`). -/
theorem ghostVar_famG (γs : GName) (q : Qp) (h : List DH) :
    ghostVar (GF := GF) (A := List (txnFamG (GF := GF)).D) γs q h ⊣⊢ ghostVar (A := List DH) γs q h :=
  .rfl

/-- lintest's `libState` from the history variable. -/
theorem pendLibH_intro (γ : PendHNames) (h : List DH) (s : linkv.PSet GSt InM)
    (hr : run tSeq tSeq.init h = some s) :
    ghostVar (GF := GF) γ.pn.s (1 : Qp).half h ⊢ pendLibH γ s := by
  iintro Hl
  ihave Hl := (ghostVar_famG γ.pn.s (1 : Qp).half h).2 $$ Hl
  unfold pendLibH pendLib
  iexists h
  isplitl [Hl]
  · iexact Hl
  · ipureintro; exact hr

/-- **lintest's update committed** at a step of the model from the state its history reaches (remote's
`pend_commit_core`, without the store): the history extended, and lintest's continuation. -/
theorem commitH_core (γ : PendHNames) (d : DH) (K : DH → IProp GF) (E : CoPset) (hsub : ⊤ \ EappH ⊆ E)
    (h : List DH) (s0 s1 : linkv.PSet GSt InM) (Hr : run tSeq tSeq.init h = some s0)
    (Hst : tSeq.step s0 d = some s1) :
    ⊢ linAUH γ K -∗ ghostVar γ.pn.s (1 : Qp).half h -∗
      |={E, ∅}=> ghostVar γ.pn.s (1 : Qp).half (h ++ [d]) ∗
        ⌜run tSeq tSeq.init (h ++ [d]) = some s1⌝ ∗ |={∅, E}=> K d := by
  iintro HU Hv
  imod (fupd_mask_subseteq hsub) with Hclose3
  unfold linAUH linAU
  imod HU with ⟨%s, Hl, HU⟩
  unfold pendLib
  icases Hl with ⟨%h0, Hl, %Hr0⟩
  ihave Hl := (ghostVar_famG γ.pn.s (1 : Qp).half h0).1 $$ Hl
  ihave %Heq := ghostVar_agree γ.pn.s h (1 : Qp).half h0 (1 : Qp).half $$ Hv Hl
  subst Heq
  have Hs0 : s = s0 := Option.some.inj (Hr0.symm.trans Hr)
  subst Hs0
  have Hr' := run_snoc tSeq tSeq.init h s s1 _ Hr Hst
  imod ghostVar_update_halves (h ++ [d]) γ.pn.s h h $$ Hv Hl with ⟨Hv, Hl⟩
  imodintro
  iframe Hv
  isplitr
  · ipureintro; exact Hr'
  ihave Hl := (ghostVar_famG γ.pn.s (1 : Qp).half (h ++ [d])).2 $$ Hl
  imod HU $$ %s1 %d [Hl] with HK
  · isplitl [Hl]
    · iexists (h ++ [d])
      isplitl [Hl]
      · iexact Hl
      · ipureintro; exact Hr'
    · ipureintro; exact Hst
  imod Hclose3 with -
  imodintro
  iexact HK

/-! ### Firing the readers -/

/-- **One reader fired** at its target, the KV's new revision (see the file header). -/
theorem fireOne (γkm : client.KMNames) (γ : PendHNames) (E : CoPset) (hR : ↑readHN ⊆ E)
    (hsub : ⊤ \ EappH ⊆ E \ ↑readHN) (rv : Nat) (σ' : KVState) (e : RRec) (he : rv < e.r)
    (he' : e.r = σ'.rev) (hσ' : BootForm σ' ∧ kvGood (gstOf σ'))
    (h : List DH) (s : linkv.PSet GSt InM) (M : GMap Nat InM) (nx : Nat)
    (Hok : run tSeq tSeq.init h = some s ∧ PendOkH s (gstOf σ') M nx) :
    ▷ readerEntry γkm γ rv e ∗ ghostVar γ.pn.s (1 : Qp).half h ∗ monoListLbOwn γkm.ch σ'.changes ⊢
      |={E}=> ▷ readerEntry γkm γ σ'.rev e ∗ ∃ h' s', ghostVar γ.pn.s (1 : Qp).half h' ∗
        ⌜run tSeq tSeq.init h' = some s' ∧ PendOkH s' (gstOf σ') M nx⌝ := by
  have he2 : ¬ σ'.rev < e.r := by omega
  have hsimp : readerEntry (GF := GF) γkm γ rv e = iprop(£ 1 ∗ (∃ K, readerInv γkm γ e K) ∗
      dghostVar e.d (DFrac.own (1 : Qp).half) (none : Option OutM) ∗ ⌜RdIn e.x⌝) := by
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
  · imod (lc_fupd_elim_later (E := E \ ↑readHN) (P := linAUH γ K)) $$ Hlc HU with HU
    obtain ⟨s', Hst, Hok'⟩ := readStepH hrd Hok.2
    imod commitH_core γ _ K (E \ ↑readHN) hsub h s s' Hok.1 Hst $$ HU Hv
      with ⟨Hv, %Hr', HK⟩
    imod HK with HK
    imod dghostVar_update_halves (some (mrunL e.x (gstOf σ')).2.1) e.d
      (none : Option OutM) (none : Option OutM) $$ Hd Hd' with ⟨Hd, -⟩
    imod dghostVar_persist e.d (1 : Qp).half (some (mrunL e.x (gstOf σ')).2.1) $$ Hd
      with #Hd
    imod Hclose $$ [HK] with -
    · inext
      iunfold readerBody
      iright
      iexists (mrunL e.x (gstOf σ')).2.1, σ'
      iframe Hd Hlb
      isplitr
      · ipureintro; exact ⟨he'.symm, hσ'.1, hσ'.2, rfl⟩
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
    icases dghostVar_agree e.d (none : Option OutM) (DFrac.own (1 : Qp).half) (some o')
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
    (hσ' : BootForm σ' ∧ kvGood (gstOf σ')) (M : GMap Nat InM) (nx : Nat) :
    ∀ (rs : List RRec) (h : List DH) (s : linkv.PSet GSt InM),
      (run tSeq tSeq.init h = some s ∧ PendOkH s (gstOf σ') M nx) →
      ([∗list] e ∈ rs, ▷ readerEntry γkm γ rv e) ∗ ghostVar γ.pn.s (1 : Qp).half h ∗
        monoListLbOwn γkm.ch σ'.changes ⊢
      |={E}=> ([∗list] e ∈ rs, ▷ readerEntry γkm γ σ'.rev e) ∗ ∃ h' s',
        ghostVar γ.pn.s (1 : Qp).half h' ∗
        ⌜run tSeq tSeq.init h' = some s' ∧ PendOkH s' (gstOf σ') M nx⌝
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

/-- **After a writer's commit at the far side** (the state `σ'` it returns, with the put's change): the plan
extended, the readers at the new revision fired, the invariant closed (see the file header). -/
theorem putClose (γkm : client.KMNames) (γ : PendHNames) (E : CoPset) (hR : ↑readHN ⊆ E)
    (hsub : ⊤ \ EappH ⊆ E \ ↑readHN) (m : InM) (hm : cacheG m) (c : HSt) (Hok : HOk c)
    (h1 : List DH) (s1 : linkv.PSet GSt InM) (M1 : GMap Nat InM) (nx1 : Nat)
    (Hr1 : run tSeq tSeq.init h1 = some s1) (σ' : KVState) (Hp1 : PendOkH s1 (gstOf σ') M1 nx1)
    (Hf : kvGood (gstOf σ') ∧ ChangesPut σ' ∧ BootForm σ' ∧ σ'.rev < 2 ^ 63 ∧
      σ'.changes = c.σ.changes ++ [[mvcc.Change.put m.key m.val (W64 0)]] ∧ σ'.rev = c.σ.rev + 1 ∧
      (σ'.leases = [] ∧ leaseZ σ'.kvs)) :
    ghostVar γ.pn.s (1 : Qp).half h1 ∗ etcdKV γkm.kv σ' ∗ monoListAuthOwn γkm.ch 1 σ'.changes ∗
      ghostMapAuth γ.pn.p 1 M1 ∗ monoListAuthOwn γ.r 1 c.rs ∗ planOk γ c.σ.changes ∗
      ([∗list] e ∈ c.rs, ▷ readerEntry γkm γ c.σ.rev e) ∗ attempted γ m ⊢
    |={E}=> ▷ pendBodyH (GF := GF) γkm γ ∗ monoListLbOwn γkm.ch σ'.changes := by
  obtain ⟨hk', hcg', hb', hr', hch, hrev, hlz'⟩ := Hf
  obtain ⟨-, -, -, -, hb, -, h1r, -⟩ := Hok
  iintro ⟨Hv, Hσ, Hch, Hm, Hrs, #Hp, Hl, #Hatt⟩
  ihave #Hlb := monoListLbOwn_get γkm.ch 1 σ'.changes $$ Hch
  imod fireAll γkm γ E hR hsub c.σ.rev σ' hrev ⟨hb', hk'⟩ M1 nx1 c.rs h1 s1
    ⟨Hr1, Hp1⟩ $$ [Hl Hv] with ⟨Hl, %h2, %s2, Hv, %Hok2⟩
  · iframe Hl Hv Hlb
  have hne : c.σ.changes ≠ [] := by
    intro h0; have := hb.rev; rw [h0] at this; simp at this; omega
  ihave #Hp' := planOk_snoc γ c.σ.changes m hm hne $$ [Hp Hatt]
  · iframe Hp Hatt
  imodintro
  iframe Hlb
  iapply bodyH_close γkm γ h2 s2 σ' M1 nx1 c.rs
    ⟨Hok2.1, Hok2.2, hk', hcg', hb', hr', show 1 ≤ σ'.rev by omega, hlz'⟩ _ σ'.rev hch.symm rfl
  iframe Hv Hσ Hch Hm Hrs Hp' Hl

end lawsG

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The cache workload's store** (`CacheStore.lean`): the writers' inputs, the KV state with the cache's
extension. -/
abbrev cacheR (γkm : client.KMNames) : RBase GF GSt InM (VIn cacheG) VOut :=
  kvR cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop

/-- **What the program knows of a successful Put** of the model input `m` answered `o`: `okFactK` (its
revision is the put of its key and value, in a state the client saw). -/
def putFact (γkm : client.KMNames) (m : InM) (o : OutM) : IProp GF :=
  if m.kind = W64 1 ∧ o.err = false then etcd_partition.okFactK γkm ⟨o.rev, m.key, m.val⟩
  else iprop(True)

instance putFact_persistent (γkm : client.KMNames) (m : InM) (o : OutM) :
    Persistent (putFact (GF := GF) γkm m o) := by
  unfold putFact
  split <;> infer_instance

instance putFact_timeless (γkm : client.KMNames) (m : InM) (o : OutM) :
    Timeless (putFact (GF := GF) γkm m o) := by
  unfold putFact etcd_partition.okFactK etcd_partition.revAtK
  split <;> infer_instance

/-- The far side's state: the KV's, of the store's facts, its changes after a lower bound's. -/
theorem sysOut (γkm : client.KMNames) (st : GSt) (l : List (List mvcc.Change)) :
    (cacheR (GF := GF) γkm).sysState st ∗ monoListLbOwn γkm.ch l ⊢
      ∃ σ : KVState, etcdKV γkm.kv σ ∗ monoListAuthOwn γkm.ch 1 σ.changes ∗
        ⌜gstOf σ = st ∧ kvGood (gstOf σ) ∧ ChangesPut σ ∧ BootForm σ ∧ σ.rev < 2 ^ 63 ∧
          l <+: σ.changes ∧ (σ.leases = [] ∧ leaseZ σ.kvs)⌝ := by
  show iprop(kvSysT γkm.kv (cacheT γkm.ch) st ∗ ⌜kvGood st⌝) ∗ _ ⊢ _
  iintro ⟨⟨Hs, %Hg⟩, #Hl⟩
  iunfold kvSysT at Hs
  icases Hs with ⟨%σ, Hσ, HT, %Hstl⟩
  obtain ⟨Hst, Hlz⟩ := Hstl
  iunfold cacheT at HT
  icases HT with ⟨Hch, %Hf⟩
  ihave %Hp := mono_list_auth_lb_valid γkm.ch 1 σ.changes l $$ Hch Hl
  iexists σ
  iframe Hσ Hch
  ipureintro
  subst Hst
  exact ⟨rfl, Hg, Hf.1, Hf.2.1, Hf.2.2, Hp.2, Hlz⟩

/-- The far side's state from the KV's. -/
theorem sysIn (γkm : client.KMNames) (σ : KVState)
    (h : kvGood (gstOf σ) ∧ ChangesPut σ ∧ BootForm σ ∧ σ.rev < 2 ^ 63) (hl : σ.leases = [] ∧ leaseZ σ.kvs) :
    etcdKV γkm.kv σ ∗ monoListAuthOwn γkm.ch 1 σ.changes ⊢
      (cacheR (GF := GF) γkm).sysState (gstOf σ) := by
  show _ ⊢ iprop(kvSysT γkm.kv (cacheT γkm.ch) (gstOf σ) ∗ ⌜kvGood (gstOf σ)⌝)
  iintro ⟨Hσ, Hch⟩
  isplitl
  · iunfold kvSysT
    iexists σ
    iframe Hσ
    isplitl
    · iunfold cacheT
      iframe Hch
      ipureintro; exact h.2
    · ipureintro; exact ⟨rfl, hl⟩
  · ipureintro; exact h.1

/-- After an abort at the far side: the invariant closed, at the same changes. -/
theorem abortClose (γkm : client.KMNames) (γ : PendHNames) (c : HSt) (Hok : HOk c) :
    (cacheR (GF := GF) γkm).sysState (gstOf c.σ) ∗ monoListLbOwn γkm.ch c.σ.changes ∗
      ghostVar γ.pn.s (1 : Qp).half c.h ∗ ghostMapAuth γ.pn.p 1 c.M ∗ monoListAuthOwn γ.r 1 c.rs ∗
      planOk γ c.σ.changes ∗ ([∗list] e ∈ c.rs, ▷ readerEntry γkm γ c.σ.rev e) ⊢
    ▷ pendBodyH (GF := GF) γkm γ := by
  iintro ⟨Hs, #Hlb, Hv, Hm, Hrs, #Hp, Hl⟩
  icases sysOut γkm _ _ $$ [Hs] with ⟨%σ', Hσ, Hch, %Hf⟩
  · iframe Hs Hlb
  obtain ⟨habs, hk', hcg', hb', hr', hpre, hlz'⟩ := Hf
  obtain ⟨Hr, Hpo, -, -, hb, hr, h1r, -⟩ := Hok
  obtain ⟨hch, hrev⟩ := abortPins c.σ σ' hb hr hb' hr' hpre habs
  rw [← habs] at Hpo
  iapply bodyH_close γkm γ c.h c.s σ' c.M c.nx c.rs ⟨Hr, Hpo, hk', hcg', hb', hr', show 1 ≤ σ'.rev by omega, hlz'⟩
    c.σ.changes c.σ.rev hch.symm hrev.symm
  iframe Hv Hσ Hch Hm Hrs Hp Hl

/-- **A successful Put's fact**, from the changes after its commit. -/
theorem putFact_put (γkm : client.KMNames) (m : InM) (hm : cacheG m) (σ σ' : KVState)
    (hb : BootForm σ) (h1r : 1 ≤ σ.rev) (hk' : σ.rev + 1 < 2 ^ 63)
    (hch : σ'.changes = σ.changes ++ [[mvcc.Change.put m.key m.val (W64 0)]]) (o : OutM)
    (ha : outEqualL m (mrunL m (gstOf σ)).2.2 o (mrunL m (gstOf σ)).2.1 = true) :
    monoListLbOwn γkm.ch σ'.changes ⊢ putFact (GF := GF) γkm m o := by
  have hrev := putAns_rev m hm (gstOf σ) o ha
  unfold putFact
  by_cases hc : m.kind = W64 1 ∧ o.err = false
  · rw [if_pos hc]
    unfold etcd_partition.okFactK etcd_partition.revAtK
    have hz : sint.Z o.rev = σ.rev + 1 := by
      rw [hrev]; simp only [gstOf]; word
    simp only
    rw [hz]
    iintro #Hlb
    isplitr
    · ipureintro; omega
    iexists σ'.changes
    iframe Hlb
    ipureintro
    rw [hch, show ((σ.rev : Int) + 1).toNat = σ.changes.length + 1 by rw [hb.rev]; omega]
    simp
  · rw [if_neg hc]
    iintro -
    ipureintro; trivial

theorem cacheG_write (x : VIn cacheG) : kvB.isWrite x.1 = true := by
  show isWriteK x.1 = true
  unfold isWriteK
  simp [x.2.2.1]

/-! ### The writes -/

variable [π : NetProtoGS] in
/-- **A pending write's update with no result**: it takes effect (once: its token), firing the readers at
the new revision. -/
theorem pendH_fire (γkm : client.KMNames) (γ : PendHNames) (n : Nat) (x : VIn cacheG) :
    ⊢ pendCtxH (GF := GF) γkm γ -∗ attempted γ x.1 -∗
      github_com.mit_pdos.etcd_grove.examples.lib.remote.pendTok (Gg := hG.goose_globalGS) γ.pn n x.1 -∗
      lin (Gg := hG.goose_globalGS) (cacheR γkm) x (fun _ => iprop(True)) := by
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
  iexists gstOf c.σ
  isplitl [Hσ Hch]
  · iapply sysIn γkm c.σ ⟨Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1⟩ Hok.2.2.2.2.2.2.2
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
  obtain ⟨habs, hk', hcg', hb', hr', hpre, hlz'⟩ := Hf
  obtain ⟨hch, hrev⟩ := putPins x.1 x.2.2 x.2.1 c.σ σ' Hok.2.2.2.2.1 Hok.2.2.2.1 Hok.2.2.2.2.2.1 hb' hcg'
    hr' hpre habs
  imod ghost_map_delete $$ Hm Htok with Hm
  have Hp1 : PendOkH c.s (gstOf σ') (GMap.delete n c.M) c.nx := by
    rw [habs]; exact pendOk_fire Hok.2.1 n x.1 hn
  imod putClose γkm γ ((⊤ \ (cacheR (GF := GF) γkm).Eop) \ ↑pendHCtxN) readHN_sub eappH_subR x.1 x.2.2 c Hok c.h c.s _ c.nx Hok.1 σ' Hp1
    ⟨hk', hcg', hb', hr', hch, hrev, hlz'⟩ $$ [Hv Hσ Hch Hm Hrs Hl] with ⟨Hb, -⟩
  · iframe Hv Hσ Hch Hm Hrs Hp Hl Hatt
  imod Hclose $$ [Hb] with -
  · iexact Hb
  imodintro
  iapply ansFor_true

variable [π : NetProtoGS] in
/-- **The writer's choice** for `Do` (remote's `pend_choice` for a writer's input `x`, see the file header):
from lintest's update (with a later credit), and the bytes `bs` `Do`'s prophecy says the answer will have,
either the update committing it at the far side's one firing, which fires the readers at the new revision,
and, at `Do`'s return with the answer of the bytes `bs`, lintest's continuation and the Put's fact
(`putFact`); or, if no answer will come, a commit now as pending and the update with no result
(`pendH_fire`). -/
theorem pendH_choice (γkm : client.KMNames) (γ : PendHNames) (x : VIn cacheG) (K : DH → IProp GF) :
    ⊢ pendCtxH γkm γ -∗ attempted γ x.1 -∗ £ 1 -∗ ▷ linAUH γ K -∗
      ∀ (known : Bool) (bs : List w8), |={⊤}=> if known then
        (∃ Φb : VOut → IProp GF, slotUpd (Gg := hG.goose_globalGS) (cacheR γkm) x Φb ∗
          (∀ o, ⌜(cacheR (GF := GF) γkm).encOut o = bs⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗
            K (kvDec x (.ok o)) ∗ putFact γkm x.1 o.1))
        else (K (kvDec x .err) ∗
          lin (Gg := hG.goose_globalGS) (cacheR γkm) x (fun _ => iprop(True))) := by
  have hw := cacheG_write x
  have hwR : (cacheR (GF := GF) γkm).B.isWrite ((cacheR (GF := GF) γkm).mi x) = true := hw
  have hinj := kvR_hinj (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop
  have hS := kvPendDec (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop
  iintro #Hinv #Hatt Hlc HU %known %bs
  cases known with
  | true =>
    simp only [↓reduceIte]
    imod dghostVar_alloc (GF := GF) (none : Option VOut) with ⟨%γc, Hγc⟩
    imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
    imod token_alloc (GF := GF) with ⟨%γf, Hf⟩
    imod inv_alloc writeHN ⊤ (iprop(
        (linAUH γ K ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option VOut)) ∨
        (token γf ∗ dghostVar γc (DFrac.own 1) (none : Option VOut)) ∨
        (∃ o : VOut, ⌜(cacheR (GF := GF) γkm).encOut o = bs⌝ ∗ dghostVar γc DFrac.discard (some o) ∗
          putFact γkm x.1 o.1 ∗ token γf ∗ (K (kvDec x (.ok o)) ∨ token γt)))) $$ [HU Hlc Hγc]
      with #Hci
    · iintro !>
      ileft
      iframe HU Hlc Hγc
    imodintro
    iexists (fun o => iprop(⌜(cacheR (GF := GF) γkm).encOut o = bs⌝ →
      dghostVar γc DFrac.discard (some o)))
    isplitl [Hf]
    · rw [slotUpd_write (cacheR γkm) hwR]
      unfold lin
      iauintro
      unfold atomic_acc
      iunfold pendCtxH at Hinv
      iinv Hinv with Hi Hclose
      try (exact pendHCtxN_sub)
      imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
      ihave #Hlb0 := monoListLbOwn_get γkm.ch 1 c.σ.changes $$ Hch
      iinv Hci with Hc Hclosec
      try (exact writeHN_sub)
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hclose2
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists gstOf c.σ
      isplitl [Hσ Hch]
      · iapply sysIn γkm c.σ ⟨Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1⟩ Hok.2.2.2.2.2.2.2
        iframe Hσ Hch
      isplit
      · -- abort: nothing moved
        iintro Hs
        imod Hclose2 with -
        imod Hclosec $$ [Hc] with -
        · inext; iexact Hc
        imod Hclose $$ [Hs Hv Hm Hrs Hl] with -
        · iapply abortClose γkm γ c Hok
          iframe Hs Hlb0 Hv Hm Hrs Hp Hl
        imodintro
        iexact Hf
      iintro Hs
      imod Hclose2 with -
      icases sysOut γkm _ _ $$ [Hs] with ⟨%σ', Hσ, Hch, %Hf⟩
      · iframe Hs Hlb0
      obtain ⟨habs, hk', hcg', hb', hr', hpre, hlz'⟩ := Hf
      obtain ⟨hch, hrev⟩ := putPins x.1 x.2.2 x.2.1 c.σ σ' Hok.2.2.2.2.1 Hok.2.2.2.1 Hok.2.2.2.2.2.1 hb'
        hcg' hr' hpre habs
      icases Hc with (⟨HU, >Hlc, >Hγc⟩ | ⟨>Hf', -⟩ | Hc)
      · imod (lc_fupd_elim_later (PROP := IProp GF)
          (E := ((⊤ \ (cacheR (GF := GF) γkm).Eop) \ ↑pendHCtxN) \ ↑writeHN)
          (P := linAUH γ K)) $$ Hlc HU with HU
        by_cases hb : ∃ o : VOut, (cacheR (GF := GF) γkm).encOut o = bs ∧
            (cacheR (GF := GF) γkm).ansOk ((cacheR (GF := GF) γkm).mi x) (gstOf c.σ) o
        · obtain ⟨o, hbo, ha⟩ := hb
          obtain ⟨s1, Hst, Hp1⟩ := hS.pendOk_ok Hok.2.1 Hok.2.2.1 x o ha
          have Hp1' : PendOkH s1 (gstOf σ') c.M c.nx := by rw [habs]; exact Hp1
          imod commitH_core γ (kvDec x (.ok o)) K (((⊤ \ (cacheR (GF := GF) γkm).Eop) \ ↑pendHCtxN) \ ↑writeHN) eappH_subW c.h c.s s1 Hok.1 Hst $$ HU Hv
            with ⟨Hv, %Hr1, HK⟩
          imod HK with HK
          imod putClose γkm γ (((⊤ \ (cacheR (GF := GF) γkm).Eop) \ ↑pendHCtxN) \ ↑writeHN) readHN_subW eappH_subWR x.1 x.2.2 c Hok _ s1 c.M c.nx Hr1 σ' Hp1'
            ⟨hk', hcg', hb', hr', hch, hrev, hlz'⟩ $$ [Hv Hσ Hch Hm Hrs Hl] with ⟨Hb, #Hlb'⟩
          · iframe Hv Hσ Hch Hm Hrs Hp Hl Hatt
          ihave #Hpf := putFact_put γkm x.1 x.2.2 c.σ σ' Hok.2.2.2.2.1 Hok.2.2.2.2.2.2.1
            (by omega) hch o.1 ha $$ Hlb'
          imod dghostVar_update (some o) γc none $$ Hγc with Hγc
          imod dghostVar_persist γc 1 (some o) $$ Hγc with #Hγc
          imod Hclosec $$ [HK Hf] with -
          · inext
            iright
            iright
            iexists o
            iframe Hγc Hf Hpf
            isplit
            · ipureintro; exact hbo
            ileft; iexact HK
          imod Hclose $$ [Hb] with -
          · iexact Hb
          imodintro
          iapply ansFor_rec (cacheR γkm) hinj γc bs x (gstOf c.σ) o hbo $$ Hγc
        · obtain ⟨s1, Hst, Hp1⟩ := hS.pendOk_errW Hok.2.1 Hok.2.2.1 x hw
          imod ghost_map_insert c.nx x.1 (Hok.2.1.fresh c.nx (Nat.le_refl _)) $$ Hm with ⟨Hm, Htk⟩
          icases ghost_map_lookup $$ Hm Htk with %hn
          imod ghost_map_delete $$ Hm Htk with Hm
          have Hp2 : PendOkH s1 (gstOf σ') (GMap.delete c.nx (GMap.insert c.nx x.1 c.M)) (c.nx + 1) := by
            rw [habs]; exact pendOk_fire Hp1 c.nx x.1 hn
          imod commitH_core γ (kvDec x .err) K (((⊤ \ (cacheR (GF := GF) γkm).Eop) \ ↑pendHCtxN) \ ↑writeHN) eappH_subW c.h c.s s1 Hok.1 Hst $$ HU Hv
            with ⟨Hv, %Hr1, HK⟩
          imod HK with -
          imod putClose γkm γ (((⊤ \ (cacheR (GF := GF) γkm).Eop) \ ↑pendHCtxN) \ ↑writeHN) readHN_subW eappH_subWR x.1 x.2.2 c Hok _ s1 _ (c.nx + 1) Hr1 σ' Hp2
            ⟨hk', hcg', hb', hr', hch, hrev, hlz'⟩ $$ [Hv Hσ Hch Hm Hrs Hl] with ⟨Hb, -⟩
          · iframe Hv Hσ Hch Hm Hrs Hp Hl Hatt
          imod Hclosec $$ [Hf Hγc] with -
          · inext
            iright
            ileft
            iframe Hf Hγc
          imod Hclose $$ [Hb] with -
          · iexact Hb
          imodintro
          iapply ansFor_none (cacheR γkm) γc bs x (gstOf c.σ) hb
      · iexfalso
        iapply token_exclusive γf $$ Hf Hf'
      · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
        icases Hc with ⟨-, -, -, >Hf', -⟩
        iexfalso
        iapply token_exclusive γf $$ Hf Hf'
    · -- `Do`'s return: the answer's bytes are `bs`, so it is the committed output
      iintro %o %hbo HΦ Hlc
      ihave #Hγo := HΦ $$ %hbo
      iinv Hci with Hc Hclosec
      try (exact writeHN_top)
      icases Hc with (⟨-, -, >Hγc⟩ | ⟨-, >Hγc⟩ | Hc)
      · icases dghostVar_agree γc (none : Option VOut) (DFrac.own 1) (some o) DFrac.discard
          $$ Hγc Hγo with %h
        cases h
      · icases dghostVar_agree γc (none : Option VOut) (DFrac.own 1) (some o) DFrac.discard
          $$ Hγc Hγo with %h
        cases h
      · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
        icases Hc with ⟨>%hbo', >#Hγo', >#Hpf, >Hf', HK⟩
        icases dghostVar_agree γc (some o') DFrac.discard (some o) DFrac.discard
          $$ Hγo' Hγo with %h
        cases h
        icases HK with (HK | >Htok')
        · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤ \ ↑writeHN)
            (P := K (kvDec x (.ok o)))) $$ Hlc HK with HK
          imod Hclosec $$ [Htok Hf'] with -
          · inext
            iright
            iright
            iexists o
            iframe Hγo' Hf' Hpf
            isplit
            · ipureintro; exact hbo'
            iright; iexact Htok
          imodintro
          iframe HK Hpf
        · iexfalso
          iapply token_exclusive γt $$ Htok Htok'
  | false =>
    -- no answer will come: commit now as pending
    simp only [Bool.false_eq_true, ↓reduceIte]
    imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γ K)) $$ Hlc HU with HU
    iunfold pendCtxH at Hinv
    iinv Hinv with Hi Hclose
    try (exact pendHCtxN_top)
    imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
    obtain ⟨s1, Hst, Hp1⟩ := hS.pendOk_errW Hok.2.1 Hok.2.2.1 x hw
    imod commitH_core γ (kvDec x .err) K (⊤ \ ↑pendHCtxN) eappH_top c.h c.s s1 Hok.1 Hst $$ HU Hv
      with ⟨Hv, %Hr1, HK⟩
    imod HK with HK
    imod ghost_map_insert c.nx x.1 (Hok.2.1.fresh c.nx (Nat.le_refl _)) $$ Hm with ⟨Hm, Htok⟩
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ (c.h ++ [kvDec x .err]) s1 c.σ (GMap.insert c.nx x.1 c.M) (c.nx + 1) c.rs
        ⟨Hr1, Hp1, Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1, Hok.2.2.2.2.2.2.1,
          Hok.2.2.2.2.2.2.2⟩
        c.σ.changes c.σ.rev rfl rfl
      iframe Hv Hσ Hch Hm Hrs Hp Hl
    imodintro
    iframe HK
    iapply pendH_fire γkm γ c.nx x $$ [] [] [Htok]
    · iunfold pendCtxH; iexact Hinv
    · iexact Hatt
    · unfold github_com.mit_pdos.etcd_grove.examples.lib.remote.pendTok; iexact Htok
/-! ### The cache's reads -/

/-- **A cache reader registers** its read of the input `x` at the revision `r` the cache will answer at
(three later credits: lintest's update's `▷`, the reader's invariant's and its entry's). It learns a lower
bound `l` of the KV's changes, the KV at revision `l.length`, and either `r` is below it (the cache cannot
answer at `r`: its answer is at or above `l.length`), or the reader is registered, with its handle (fired at
once if the KV is at `r`). -/
theorem pendH_register (γkm : client.KMNames) (γ : PendHNames) (x : InM)
    (hrd : RdIn x) (r : Nat) (K : DH → IProp GF) :
    ⊢ pendCtxH γkm γ -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗ ▷ linAUH γ K ={⊤}=∗
      ∃ l : List (List mvcc.Change), monoListLbOwn γkm.ch l ∗
        (⌜r < l.length⌝ ∨ ∃ n γd γt, ⌜l.length ≤ r⌝ ∗ readerTok γkm γ n ⟨r, x, γd, γt⟩ K) := by
  iintro #Hinv Hlc1 Hlc2 Hlc3 HU
  imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γ K)) $$ Hlc1 HU with HU
  imod dghostVar_alloc (GF := GF) (none : Option OutM) with ⟨%γd, Hd⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_top)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  ihave #Hlb := monoListLbOwn_get γkm.ch 1 c.σ.changes $$ Hch
  have hrv := Hok.2.2.2.2.1.rev
  rcases Nat.lt_trichotomy c.σ.rev r with hlt | heq | hgt
  · -- the KV is below `r`: registered, unfired
    have hs := dghostVar_split (GF := GF) γd (none : Option OutM) (DFrac.own (1 : Qp).half)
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
    obtain ⟨s', Hst, Hok'⟩ := readStepH hrd Hok.2.1
    imod commitH_core γ _ K (⊤ \ ↑pendHCtxN) eappH_top c.h c.s s' Hok.1 Hst $$ HU Hv
      with ⟨Hv, %Hr', HK⟩
    imod HK with HK
    imod dghostVar_update (some (mrunL x (gstOf c.σ)).2.1) γd (none : Option OutM)
      $$ Hd with Hd
    imod dghostVar_persist γd 1 (some (mrunL x (gstOf c.σ)).2.1) $$ Hd with #Hd
    imod inv_alloc readHN _ (readerBody γkm γ ⟨r, x, γd, γt⟩ K) $$ [HK] with #HI
    · inext
      iunfold readerBody
      iright
      iexists (mrunL x (gstOf c.σ)).2.1, c.σ
      iframe Hd Hlb
      isplitr
      · ipureintro
        exact ⟨heq, Hok.2.2.2.2.1, Hok.2.2.1, rfl⟩
      ileft; iexact HK
    imod monoListAuthOwn_update_app [(⟨r, x, γd, γt⟩ : RRec)] $$ Hrs with ⟨Hrs, #Hrlb⟩
    ihave #Hidx := monoListIdxOwn_get c.rs.length (⟨r, x, γd, γt⟩ : RRec) (by simp) $$ Hrlb
    imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
    · iapply bodyH_close γkm γ _ s' c.σ c.M c.nx (c.rs ++ [⟨r, x, γd, γt⟩])
        ⟨Hr', Hok', Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1, Hok.2.2.2.2.2.2.1,
          Hok.2.2.2.2.2.2.2⟩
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
    (K : DH → IProp GF) (l : List (List mvcc.Change)) (hl : e.r ≤ l.length) :
    ⊢ pendCtxH γkm γ -∗ readerTok γkm γ n e K -∗ monoListLbOwn γkm.ch l -∗ £ 1 ={⊤}=∗
      ∃ (o : OutM) (σr : KVState), K (e.x, .ok o) ∗ monoListLbOwn γkm.ch σr.changes ∗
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
    have h2 := Hok.2.2.2.2.1.rev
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
  · icases dghostVar_agree e.d (none : Option OutM) (DFrac.own (1 : Qp).half) (some o0)
      DFrac.discard $$ Hd' Hd0 with %hc
    cases hc
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o, Hc⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%σr, Hc⟩
  icases Hc with ⟨>#Hd, >#Hlbr, >%Hf, HK⟩
  icases HK with (HK | >Htok')
  · imod (lc_fupd_elim_later (E := (⊤ \ ↑pendHCtxN) \ ↑readHN) (P := K (e.x, .ok o))) $$ Hlc HK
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
theorem pendH_attempt (γ : PendHNames) (L : List (Nat × Nat)) (c j : Nat) (x : InM) (E : CoPset)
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
theorem attemptedAt_agree (γ : PendHNames) (c j : Nat) (x y : InM) :
    ⊢ attemptedAt (GF := GF) γ c j x -∗ attemptedAt γ c j y -∗ ⌜x = y⌝ := by
  iintro Hx Hy
  iunfold attemptedAt at Hx Hy
  iapply ghostMapElem_agree $$ Hx Hy

/-- A used slot is used once. -/
theorem slotUsed_excl (γ : PendHNames) (c j : Nat) (x y : InM) :
    ⊢ slotUsed (GF := GF) γ c j x -∗ slotUsed γ c j y -∗ False := by
  iintro Hx Hy
  iunfold slotUsed at Hx Hy
  icases Hx with ⟨Hx, -⟩
  icases Hy with ⟨Hy, -⟩
  icases ghostMapElem_ne γ.t (c, j) (c, j) (DFrac.own 1) true true $$ Hx Hy with %h
  try exact absurd rfl h

/-- An attempted slot is one of the slots. -/
theorem attemptedAt_mem (γ : PendHNames) (L : List (Nat × Nat)) (c j : Nat) (x : InM) (E : CoPset)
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

end slotsG

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### The start -/

/-- `sysOut` at the global ghost state (the store as a machine's boot share sees it, `kvRG`: the same
`sysState` as `cacheR`'s). -/
theorem sysOutG (γkm : client.KMNames) (st : GSt) (l : List (List mvcc.Change)) :
    (kvRG (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop).sysState st ∗ monoListLbOwn γkm.ch l ⊢
      ∃ σ : KVState, etcdKV γkm.kv σ ∗ monoListAuthOwn γkm.ch 1 σ.changes ∗
        ⌜gstOf σ = st ∧ kvGood (gstOf σ) ∧ ChangesPut σ ∧ BootForm σ ∧ σ.rev < 2 ^ 63 ∧
          l <+: σ.changes ∧ (σ.leases = [] ∧ leaseZ σ.kvs)⌝ := by
  show iprop(kvSysT γkm.kv (cacheT γkm.ch) st ∗ ⌜kvGood st⌝) ∗ _ ⊢ _
  iintro ⟨⟨Hs, %Hg⟩, #Hl⟩
  iunfold kvSysT at Hs
  icases Hs with ⟨%σ, Hσ, HT, %Hstl⟩
  obtain ⟨Hst, Hlz⟩ := Hstl
  iunfold cacheT at HT
  icases HT with ⟨Hch, %Hf⟩
  ihave %Hp := mono_list_auth_lb_valid γkm.ch 1 σ.changes l $$ Hch Hl
  iexists σ
  iframe Hσ Hch
  ipureintro
  subst Hst
  exact ⟨rfl, Hg, Hf.1, Hf.2.1, Hf.2.2, Hp.2, Hlz⟩

/-- **The invariant at the workload's start** (see the file header): from the far side's state at the
model's start (with a lower bound of the boot's changes) and the slots `L`, the invariant, lintest's
`libState` at the model's start, the slots' invariant and their tokens. At the global ghost state (the
workload's boot share is allocated there, `etcd_dist.cache_start`). -/
theorem pendH_alloc (γkm : client.KMNames) (L : List (Nat × Nat)) (hL : L.Nodup) :
    ⊢ (kvRG (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop).sysState kvB.init -∗
      monoListLbOwn γkm.ch ([[]] : List (List mvcc.Change)) ={⊤}=∗
      ∃ γ : PendHNames, pendCtxH γkm γ ∗ pendLibH γ tSeq.init ∗ slotsCtx γ L ∗
        [∗list] k ∈ L, slotTok γ k.1 k.2 := by
  iintro Hs #Hlb
  icases sysOutG γkm _ _ $$ [Hs] with ⟨%σ0, Hσ, Hch, %Hf⟩
  · iframe Hs Hlb
  obtain ⟨habs, hk, hcg, hb, hr, hpre, hlz⟩ := Hf
  have hrev : σ0.rev = 1 := by
    have h1 := congrArg GSt.rev habs
    simp only [gstOf] at h1
    exact rev_of_w64 (b := 1) (by omega) (by omega) h1
  have hch : σ0.changes = [[]] := by
    have hl : σ0.changes.length = 1 := by rw [← hb.rev]; exact hrev
    exact (hpre.eq_of_length (by rw [hl]; rfl)).symm
  have Hok : HOk ⟨[], tSeq.init, σ0, ∅, 0, []⟩ := by
    refine ⟨rfl, ?_, hk, hcg, hb, hr, show 1 ≤ σ0.rev by omega, hlz⟩
    show PendOkH tSeq.init (gstOf σ0) ∅ 0
    rw [habs]
    exact (pendOk_init : PendOkH (linkv.pInit kvB) kvB.init (∅ : GMap Nat InM) 0)
  imod ghostVar_alloc (GF := GF) ([] : List DH) with ⟨%γs, Hv⟩
  icases (ghostVar_split_half γs 1 ([] : List DH)).mp $$ Hv with ⟨Hv1, Hv2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := InM) with ⟨%γp, Hm⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List RRec)) with ⟨%γr, Hrs, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat) (V := Bool) with ⟨%γt, HT⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat) (V := InM) with ⟨%γa, HA⟩
  imod slots_insert γt L ∅ hL (fun _ _ => rfl) (fun k b h => by cases h) $$ HT
    with ⟨%T, HT, %HT, Htoks⟩
  ihave #Hp := planOk_boot (GF := GF) ⟨⟨γs, γp⟩, γr, γt, γa⟩
  imod inv_alloc pendHCtxN ⊤ (pendBodyH γkm ⟨⟨γs, γp⟩, γr, γt, γa⟩) $$ [Hv1 Hσ Hch Hm Hrs] with #Hinv
  · iapply bodyH_close γkm ⟨⟨γs, γp⟩, γr, γt, γa⟩ [] tSeq.init σ0 ∅ 0 [] Hok [[]] σ0.rev hch.symm rfl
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
  · iapply (pendLibH_intro (GF := GF) ⟨⟨γs, γp⟩, γr, γt, γa⟩ [] tSeq.init rfl)
    iexact Hv2
  · iunfold slotTok
    iexact Htoks

end start

end etcd_dist_client
end EtcdGrove
end Perennial
