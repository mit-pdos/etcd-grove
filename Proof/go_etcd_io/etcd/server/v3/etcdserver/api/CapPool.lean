/-
**The capability map's lock, with its reader slots pooled** (prove-ps2-cap, 2026-11-23): what
`etcdserver/api`'s package fact holds (`capInit`, the instance in `apply/Base.lean`), so that
`IsCapabilityEnabled` (`capability.go`) can read-lock `enableMapMu` and read `enabledMap`.
Lean-first (no Rocq counterpart).

`enableMapMu` guards `enabledMap` (`capMapP`): `enabledMap` holds a map that nothing writes after
the package's initializer (`init()` sets it to a fresh map literal; `UpdateCapability` sets it,
under the write lock, to one of `capabilityMaps`' inner maps, which nothing writes either:
`EnableCapability`, the only writer of a map's entries, is called by etcd's tests only), or `nil`
(`capabilityMaps[v]` of a version it does not list). So the lock's invariant holds the variable at
a fraction and its map read-only (`↦$□`): a writer under the guard (`isRWMutexGuard`, kept in the
fact for `UpdateCapability`, whose callers `RaftCluster.Recover`/`SetVersion` are still assumed)
may store another read-only map or `nil`.

The reader slots are in a thread pool at level 0 (`threadPool.isThreadPoolL`, Perennial's
`sync.init_RWMutex_threadPoolL`): a reader borrows one with a level-0 token for the critical
section and gets the token back after `RUnlock` (`IsCapabilityEnabled.spec`; its callers, v3rpc's
interceptors, pay with a gRPC run's level 0, `RevokeCtx.lean`'s header). The pool needs
`threadBound GF ≤ 2 ^ 30` (the lock's `actualMaxReaders`), which the initializer cannot assume:
the fact gives the pool under that bound (`∀ _ : threadBound GF ≤ 2 ^ 30, …`), and the initializer
builds it when the bound holds (`capInit_alloc`).
-/
module

public import Code.go_etcd_io.etcd.server.v3.etcdserver.api
public import Perennial.Golang.Theory.Map
public import Perennial.Proof.sync
public import Perennial.Proof.sync.RWMutexThreads
public import GeneratedProof.github_com.Masterminds.semver.v3

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace go_etcd_io.etcd.server.v3.etcdserver.api

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What `enableMapMu` guards, at the fraction `q`**: `enabledMap` holds `nil` or a read-only
map, and `curVersion` (recover-proof, 2026-12-03: `UpdateCapability` writes it under the write lock)
holds `nil` or a read-only version. -/
def capMapP (q : Qp) : IProp GF :=
  iprop(∃ m cv : Loc, typedPointsto (globalAddr enabledMap) m (DFrac.own q) ∗
    typedPointsto (globalAddr curVersion) cv (DFrac.own q) ∗
    (⌜m = map.nil⌝ ∨ ∃ mm : GMap GoString Bool, m ↦$□ mm) ∗
    (⌜cv = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, cv ↦□ x))

instance capMapP_fractional : Fractional (capMapP (GF := GF)) where
  fractional q1 q2 := by
    unfold capMapP
    constructor
    · iintro ⟨%m, %cv, Hm, Hcv, #Hc, #Hv⟩
      icases (typedPointsto_frac_add _ _ q1 q2).1 $$ Hm with ⟨H1, H2⟩
      icases (typedPointsto_frac_add _ _ q1 q2).1 $$ Hcv with ⟨V1, V2⟩
      isplitl [H1 V1]
      · iexists m, cv; iframe; iframe #
      · iexists m, cv; iframe; iframe #
    · iintro ⟨⟨%m1, %cv1, H1, V1, #Hc, #Hv⟩, ⟨%m2, %cv2, H2, V2, -, -⟩⟩
      icombine H1 H2 gives %Hm
      icombine V1 V2 gives %Hcv
      subst Hm Hcv
      iexists m1, cv1
      isplitl [H1 H2]
      · iapply (typedPointsto_frac_add _ _ q1 q2).2; iframe
      isplitl [V1 V2]
      · iapply (typedPointsto_frac_add _ _ q1 q2).2; iframe
      iframe #

/-- **Every value of the capability table `cmm` is a read-only map** (persistent; recover-proof,
2026-12-03): what `capabilityMaps`' initializer builds (a map literal of map literals) and nothing
writes after (`EnableCapability`, the only writer of an inner map, is called by etcd's tests only). -/
def capMapsAcc (cmm : GMap GoString Loc) : IProp GF :=
  iprop(□ ∀ (k : GoString) (v : Loc), ⌜cmm !! k = some v⌝ → ∃ mm : GMap GoString Bool, v ↦$□ mm)

instance capMapsAcc_persistent (cmm : GMap GoString Loc) : Persistent (capMapsAcc (GF := GF) cmm) := by
  unfold capMapsAcc; infer_instance

theorem capMapsAcc_empty : ⊢ capMapsAcc (GF := GF) (∅ : GMap GoString Loc) := by
  unfold capMapsAcc
  imodintro
  iintro %k %v %H
  simp at H

theorem capMapsAcc_ins (cmm : GMap GoString Loc) (k : GoString) (v : Loc) (mm : GMap GoString Bool) :
    (v ↦$□ mm : IProp GF) ∗ capMapsAcc cmm ⊢ capMapsAcc (<[k := v]> cmm) := by
  unfold capMapsAcc
  iintro ⟨#Hv, #Ha⟩
  imodintro
  iintro %k' %v' %H
  by_cases hk : k = k'
  · subst hk
    rw [GMap.lookup_insert] at H
    cases H
    iexists mm
    iexact Hv
  · rw [GMap.lookup_insert_ne _ _ hk] at H
    iapply Ha
    ipureintro; exact H

/-- **The capability table** (persistent): `capabilityMaps` holds a read-only map whose values are
read-only maps (`capMapsAcc`), so that `UpdateCapability`'s `capabilityMaps[curVersion.String()]` is
`nil` or a read-only map. -/
def capMapsOk : IProp GF :=
  iprop(∃ (cm : Loc) (cmm : GMap GoString Loc),
    typedPointsto (globalAddr capabilityMaps) cm DFrac.discard ∗ cm ↦$□ cmm ∗ capMapsAcc cmm)

instance capMapsOk_persistent : Persistent (capMapsOk (GF := GF)) := by
  unfold capMapsOk; infer_instance

/-- The pool's namespace. -/
def capPoolN : Namespace := nroot .@ "api_capability_pool"

/-- **The package fact** (persistent): the lock's guard (a writer's, `UpdateCapability`; recover-proof,
2026-12-03: outside the thread bound, which only the readers' pool needs), the capability table
(`capMapsOk`), and, under the thread bound the lock's reader counter needs, its reader slots, pooled
at level 0. -/
def capInit : IProp GF :=
  iprop(sync.isRWMutexGuard (globalAddr enableMapMu) capMapP ∗ capMapsOk ∗
    ∀ (_ : threadBound GF ≤ 2 ^ 30), ∃ γ : GName,
    threadPool.isThreadPoolL capPoolN 0 γ (sync.ownRWMutex (globalAddr enableMapMu) capMapP))

instance capInit_persistent : Persistent (capInit (GF := GF)) := by
  unfold capInit; infer_instance

end defs

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [sync_sem : sync.Assumptions]

/-- **The fact's allocation** (the package's initializer): from `enabledMap` holding a read-only
map, `curVersion` at `nil`, the capability table and the fresh lock, the guard, and the pool when the
thread bound holds (otherwise only the guard and the table: the readers' part is vacuous). -/
theorem capInit_alloc (E : CoPset) (m : Loc) (mm : GMap GoString Bool) (cm : Loc)
    (cmm : GMap GoString Loc) :
    typedPointsto (GF := GF) (globalAddr enabledMap) m (DFrac.own 1) ∗ m ↦$□ mm ∗
      typedPointsto (GF := GF) (globalAddr curVersion) (zero_val Loc) (DFrac.own 1) ∗
      typedPointsto (GF := GF) (globalAddr capabilityMaps) cm (DFrac.own 1) ∗ cm ↦$□ cmm ∗
      capMapsAcc cmm ∗
      typedPointsto (GF := GF) (globalAddr enableMapMu) (zero_val sync.RWMutex) (DFrac.own 1) ⊢
    |={E}=> capInit := by
  iintro ⟨Hm, #Hmm, Hcv, Hcm, #Hcmm, #Hacc, Hmu⟩
  ipersist Hcm
  imod (sync.init_RWMutex capMapP (E := E) (globalAddr enableMapMu)) $$ [Hm Hcv] Hmu with Htoks
  · inext
    unfold capMapP
    iexists m, (zero_val Loc)
    iframe Hm Hcv
    isplitl []
    · iright
      iexists mm
      iexact Hmm
    · ileft
      ipureintro; rfl
  obtain ⟨n, hn⟩ : ∃ n, Int.toNat sync.rwmutex.actualMaxReaders = n + 1 :=
    ⟨Int.toNat sync.rwmutex.actualMaxReaders - 1, by have := sync.actualMaxReaders_ge_2; omega⟩
  rw [hn]
  simp only [List.replicate]
  icases Htoks with ⟨Htok, Htoks⟩
  icases persistent_entails_left (sync.ownRWMutex_isRWMutexGuard (globalAddr enableMapMu) capMapP)
    $$ Htok with ⟨Htok, #Hguard⟩
  by_cases Hb : threadBound GF ≤ 2 ^ 30
  · imod threadPool.initL capPoolN 0 (sync.ownRWMutex (globalAddr enableMapMu) capMapP) E (n + 1)
      (by have := sync.threadBound_le_actualMaxReaders Hb; omega) $$ [Htok Htoks] with ⟨%γ, #HP⟩
    · simp only [List.replicate]
      iframe
    imodintro
    unfold capInit
    iframe Hguard
    isplitl []
    · unfold capMapsOk
      iexists cm, cmm
      iframe #
    iintro %_
    iexists γ
    iframe #
  · imodintro
    unfold capInit
    iframe Hguard
    isplitl []
    · unfold capMapsOk
      iexists cm, cmm
      iframe #
    iintro %H
    exact absurd H Hb

end alloc

end go_etcd_io.etcd.server.v3.etcdserver.api

end Perennial
