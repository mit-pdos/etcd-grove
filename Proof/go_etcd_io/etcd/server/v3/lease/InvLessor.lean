/-
The lessor's lock and what it holds (`server/lease/lessor.go`, 2026-10-13, unit 8 of the
backend). Lean-first (no Rocq counterpart); see `notes/decisions.md`, "The lessor's KV-facing
methods and the live leases (unit 8)".

**The lock** `le.mu` (an `RWMutex`, `lessorMu lp γl`): the fields `leaseMap` (the granted leases,
id to `*Lease`), `itemMap` (item to lease id) and `rd` (the range deleter), and the lessor's half
of the **live-lease set**: a ghost variable `γl` (the store's `γ.leases`) at `(lp, L)`, `L` the
domain of `leaseMap`. Every `*Lease` of the map is `isLeaseObj`: not nil, its own lock `l.mu`
guarding its `itemSet`.

**The lease owner's half** (`leaseOwn γl L`): the other half of `γl`, held by the apply thread
(the one goroutine that grants and revokes leases: `lessor.Grant`/`Revoke` run only in the
applier). Holding it, `L` is the live set: `Attach(id, …)` of an `id ∈ L` succeeds, `Lookup(id)`
returns non-nil exactly for `id ∈ L`. A lease known live is a pure fact `id ∈ L` relative to the
half the caller holds, not a persistent fact: `Revoke` takes the half and shrinks `L`.

**The readers** (`lessorRd lp γl`): `GetLease` and `Lookup` take `le.mu`'s read lock, which needs a
reader slot (`sync.ownRWMutex`); the writers (`Attach`, `Detach`, `SetRangeDeleter`) only the
guard.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.Base
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.SavedProp
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.Token
public import Perennial.Proof.ThreadPool
public import Spec.go_uber_org.zap.Defs
public import GooseLang.Ext.Clock.RealTime
public import Perennial.Ghost.MonoNat
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTime
public import GooseLang.Ext.Clock.EnvAssumption
public import Proof.go_etcd_io.etcd.server.v3.lease.RealTimeReached
public import Perennial.Golang.Theory.Unsafe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace go_etcd_io.etcd.server.v3.lease

deriving instance DecidableEq for LeaseItem

/-- A `LeaseItem` is countable through its key (ghost state stores item sets: Part B). -/
instance LeaseItem.countable [GooseExts] : Pos.Countable LeaseItem :=
  .ofInjective (fun it => Pos.Countable.encode it.Key')
    (fun a b h => by cases a; cases b; simp only at h; rw [Pos.encode_inj h])

end go_etcd_io.etcd.server.v3.lease

namespace EtcdGrove

/-- (moved from `LeaseTimeInv.lean`, #90 pg48, S8b: `Renew`'s post names it) **A promise**, `τ0 + t·10⁹/(1+ρ)`: a request sent at real time `τ0` or later, answered with TTL `t` seconds
(`etcd_dist.promiseUntil`'s value, in the lessor mints' form). -/
def promiseUntilK (τ0 : Rat) (t : w64) : Rat :=
  τ0 + ((sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)

namespace lease

/-- **The lease mode of a cluster** (the caller's choice): `none`, the cluster grants no lease;
`mono`, it grants leases that never expire during the run (the deployment premise
`lease.leasesNoExpiry`); `revocable`, it grants leases the server expires and revokes (admitted by
the expiry stage's Part X-a, 2026-11-04, under the open premise `srvRevokeOpen`; until then
`lease.bootCfg` and `lease.runCfg` were `False` there). (Moved from `LeaseApi.lean`, 2026-11-04, for
`lease.runCfg`; to here, 2026-11-04, X7 option (iii): `KVNames.lm` and `AEnv.lm` name it.) -/
inductive Mode
  | none
  | mono
  | revocable
  deriving DecidableEq

/-- (nx, D1, coordinator-E #84 7637478512) **A deployment's no-expiry bit** at the lease mode `m` and the auth
mode `on`: `true` in the monotone mode and in the revocable mode with auth on, the deployments whose boot premise
(`lease.bootCfg`) says no lease expires during the run; what `NewServer` gives its lessor (`NewLessor`'s `nx`,
`lessorNx`). -/
def nxOf (m : Mode) (on : Bool) : Bool :=
  match m with
  | .none => false
  | .mono => true
  | .revocable => on


open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section fields
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- `&le.<f>` -/
abbrev lF (f : GoString) (lp : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.lease.lessor f lp

/-- `&l.<f>` (a `*Lease`) -/
abbrev lsF (f : GoString) (l : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.lease.Lease f l

/-- `&it.<f>` (a `*LeaseWithTime`) -/
abbrev lwF (f : GoString) (p : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.lease.LeaseWithTime f p

/-- `&n.<f>` (a `*LeaseExpiredNotifier`) -/
abbrev nF (f : GoString) (p : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.lease.LeaseExpiredNotifier f p

/-- The lessor `lp` as a `Lessor` interface value. -/
abbrev lessorIface (lp : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty) #lp

end fields

section keys
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
variable [LeaseItem.TypeAssumptions]

/-- A `LeaseItem` is its key: its Go value determines it (the field read is deterministic). -/
instance leaseItem_intoValInj [go.BasicIntoValInj] : go.IntoValInj LeaseItem where
  intoVal_inj x y h := by
    have hx := (LeaseItem.TypeAssumptions.get_Key x).isGoStep_det_internal.isGoStep_pure_det
    have hy := (LeaseItem.TypeAssumptions.get_Key y).isGoStep_det_internal.isGoStep_pure_det
    rw [h] at hx
    have h2 := congrFun (hx.symm.trans hy) (Val #(x.Key'))
    simp only [eq_iff_iff, true_iff] at h2
    have h3 : (#(x.Key') : val) = #(y.Key') := by
      have := h2.symm
      injection this
    have h4 : x.Key' = y.Key' := go.intoVal_inj h3
    cases x; cases y
    simp only at h4
    subst h4; rfl

end keys

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-! ### Close-once channels (prove-ps2-lease, prove-ps2-renew, 2026-11-21)

The lessor's channels on which nothing is ever sent and which are closed at most once, received on by
anyone (`demotec`, `stopC`, a lease's `revokec`), each keep their state in an invariant of their own,
`onceChanInv`, holding the close token once closed. -/

/-- **The state of a close-once channel** `γc` with close token `γt` (`demotec`, `stopC`, a lease's
`revokec`: prove-ps2-lease and prove-ps2-renew, 2026-11-21): open (nothing is ever sent), or closed
with the token inside, so a second close is refuted. Any receiver can step it (`once_recvAu`).
(#90 keepAliveOnce R (2), ledger Session 35) Once closed, also the closer's payload `□ P` (`True` but for a lease's
`revokec`, whose payload is `ltRevAnc`), which a receiver gets (`once_recvAuP`). -/
def onceChanInv (γc : ChanNames) (γt : GName) (P : IProp GF := iprop(True)) : IProp GF :=
  iprop(∃ st : ChanState Unit, ownChan γc Unit st ∗
    (match st with
      | .Idle | .RcvPending => iprop(True)
      | .Closed [] => token γt ∗ □ P
      | _ => iprop(False)))

def onceChanN : Namespace := nroot .@ "lessor_once"

/-- The namespace of `demotec`'s outer invariant (`demoteOuter`). -/
def demoteOuterN : Namespace := nroot .@ "lessor_demote"

/-- **A close-once channel `c`** (persistent): a channel whose state is `onceChanInv` at the close
token `γt` and payload `P`; what a receiver (`Renew`, of `demotec`, `stopC` and `revokec`) needs. -/
def onceRecv (c : GoChan) (γt : GName) (P : IProp GF := iprop(True)) : IProp GF :=
  iprop(∃ γc : ChanNames, isChan c γc Unit ∗ inv onceChanN (onceChanInv γc γt P))

instance onceRecv_persistent (c : GoChan) (γt : GName) (P : IProp GF) :
    Persistent (onceRecv (GF := GF) c γt P) := by
  unfold onceRecv; infer_instance

/-- **The right to close a lease's `revokec`** (unit T3, 2026-10-24): `NewLease` makes it,
`Revoke` closes the channel with it; (prove-ps2-renew, 2026-11-21) a close-once channel (`onceRecv`,
which `Renew` receives on) and its close token; (#90 keepAliveOnce R (2)) at the close's payload `P` (a lease's
`ltRevAnc γl id`, which `Revoke` proves before it closes). -/
def revokeCloser (c : GoChan) (P : IProp GF) : IProp GF :=
  iprop(∃ γt : GName, onceRecv c γt P ∗ token γt)

/-- **The receive side of a lease's `revokec`** (persistent; prove-ps2-renew, 2026-11-21): a
close-once channel (`leaseMeta`; `Renew` waits on it), at the close's payload `P`. -/
def revokeRecv (c : GoChan) (P : IProp GF) : IProp GF :=
  iprop(∃ γt : GName, onceRecv c γt P)

instance revokeRecv_persistent (c : GoChan) (P : IProp GF) : Persistent (revokeRecv (GF := GF) c P) := by
  unfold revokeRecv; infer_instance

/-- The closer's receive side. -/
theorem revokeCloser_recv (c : GoChan) (P : IProp GF) :
    revokeCloser (GF := GF) c P ⊢ revokeCloser c P ∗ revokeRecv c P := by
  iintro H
  iunfold revokeCloser at H
  icases H with ⟨%γt, #Hr, Ht⟩
  isplitl [Ht]
  · iunfold revokeCloser; iexists γt; iframe Ht Hr
  iunfold revokeRecv; iexists γt; iexact Hr

/-- **The lessor's reader-side ghost names** (the lease-keys plan, Part B, 2026-10-31): the
history of its snapshots (`γr.1`, a monotone list) and the item sets' map (`γr.2.1`, each `*Lease`
to its item set); (the lease-grant plan's D2, 2026-11-02) and the lessor's **mode** (`γr.2.2.1`):
`true` for a lessor whose history is monotone (no lease ever leaves its map: `histMono`, which its
`Revoke` and `Recover` would break, so they take the other mode, `lessorRevocable`), fixed by
`NewLessor`'s caller; (the lease-expiry plan's E3 (c), 2026-11-05) and the ids the lessor ever
had (`γr.2.2.2.1`, a ghost variable `U` in halves: `lessorRdBody`'s and the owner's, `leaseEver`);
(the lease-expiry plan's S2–S4, Q-S6, 2026-11-05) and the TTLs the leases were requested at
(`γr.2.2.2.2.1`, a ghost map of discarded elements, id to requested TTL: `leaseReqIs`, `reqOk`);
(auth-lease S4 item 7b, 2026-11-17) and the windows' mono-list (`γr.2.2.2.2.2.1`: `winsOk`, `lastWin`,
`lessorWinTie`); (prove-ps2-lease, 2026-11-21) and the ghost variable of `demotec`'s value
(`γr.2.2.2.2.2.2.1`: `demoteTie`, `demoteOuter`); (prove-ps2-newlessor3, 2026-11-21) and the expiry
notifier's cell (`notifCell`: `γr.2.2.2.2.2.2.2.1`, a fractional ghost variable whose shares `le.mu`
holds, `notifShare`; `γr.2.2.2.2.2.2.2.2.1`, the expiry loop's token, `notifRTok`;
`γr.2.2.2.2.2.2.2.2.2.1`, who took the cell); (lease-timing, 2026-12-08) and the name of the lessor's reader
pool's loan count (`lrnPool γr`, `γr.2.2.2.2.2.2.2.2.2.2.1`: `lessorRdPool`, whose loans a lease's expiry pool
also takes, `leaseExpPool`) and of its stock flag (`lrnStock γr`, `γr.2.2.2.2.2.2.2.2.2.2.2.1`: `lessorPoolBody`);
(lease timing stage B, 2026-12-08) and the lessor's time ghost's names (`lrnTime γr`, a `LessorTimeNames`:
the epoch, the expiry histories, the seals, the epochs' ends and starts, the saved predicates; `lessorTimeInv`).
The mode is `γr.2.2.1`. -/
abbrev LessorRdNames :=
  GName × GName × Bool × GName × GName × GName × GName × GName × GName × GName × GName × GName ×
    LessorTimeNames

/-- The name of the lessor's reader pool's loan count (`lessorRdPool`). -/
abbrev lrnPool (γr : LessorRdNames) : GName := γr.2.2.2.2.2.2.2.2.2.2.1

/-- The name of the lessor's reader pool's stock flag (`lessorPoolBody`). -/
abbrev lrnStock (γr : LessorRdNames) : GName := γr.2.2.2.2.2.2.2.2.2.2.2.1

/-- The names of the lessor's time ghost (`lessorTimeInv`; lease timing stage B). -/
abbrev lrnTime (γr : LessorRdNames) : LessorTimeNames := γr.2.2.2.2.2.2.2.2.2.2.2.2

/-- **A snapshot of the lessor**: its lease map (id to `*Lease`), its item map (item to id) and
(the lease-expiry plan's R5, 2026-11-04) its TTLs (id to the lease's `ttl` field, which `Grant` and
`Recover` set before the lease enters the map and nothing writes after: `ttlTie`). -/
abbrev LSnap := GMap w64 Loc × GMap LeaseItem w64 × GMap w64 w64

/-- The values of the lessor's ghost map `γl`: at `false` its location, the name of its grant
guard (D19n), (unit T3) of its closers' map `γcl` (lease id to `*Lease`) and (Part B) its
reader-side names, at `true` its live set. -/
abbrev LessorGV := (Loc × GName × GName × LessorRdNames) ⊕ List w64

/-- The lessor's ghost map `γl`'s contents: its location and its names at `false` (pinned for
good), its live set at `true`. -/
def lessorGhost (lp : Loc) (γga γcl : GName) (γr : LessorRdNames) (L : List w64) :
    GMap Bool LessorGV :=
  (((∅ : GMap Bool LessorGV).insert false (Sum.inl (lp, γga, γcl, γr))).insert true (Sum.inr L))

/-- A share `q` of the live set `L` (the ghost map `γl`'s element `true`). -/
def leaseFrag (γl : GName) (q : Qp) (L : List w64) : IProp GF :=
  ghostMapElem γl true (DFrac.own q) (Sum.inr L : LessorGV)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The lessor of `γl` is at `lp`, its grant guard named `γga`, its closers' map `γcl` and its
reader-side names `γr` (persistent: the ghost map's element `false`, discarded). -/
def lessorPinAll (γl : GName) (lp : Loc) (γga γcl : GName) (γr : LessorRdNames) : IProp GF :=
  ghostMapElem γl false DFrac.discard (Sum.inl (lp, γga, γcl, γr) : LessorGV)

instance lessorPinAll_persistent (γl : GName) (lp : Loc) (γga γcl : GName) (γr : LessorRdNames) :
    Persistent (lessorPinAll (GF := GF) γl lp γga γcl γr) := by
  unfold lessorPinAll; infer_instance

omit package_sem in
instance lessorPinAll_timeless (γl : GName) (lp : Loc) (γga γcl : GName) (γr : LessorRdNames) :
    Timeless (lessorPinAll (GF := GF) γl lp γga γcl γr) := by
  unfold lessorPinAll; infer_instance

/-- The lessor of `γl` is at `lp`, its grant guard named `γga`, its closers' map `γcl`
(persistent). -/
def lessorPinG (γl : GName) (lp : Loc) (γga γcl : GName) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinAll γl lp γga γcl γr)

instance lessorPinG_persistent (γl : GName) (lp : Loc) (γga γcl : GName) :
    Persistent (lessorPinG (GF := GF) γl lp γga γcl) := by
  unfold lessorPinG; infer_instance

/-- The lessor of `γl` has the reader-side names `γr` (persistent). -/
def lessorPinR (γl : GName) (γr : LessorRdNames) : IProp GF :=
  iprop(∃ (lp : Loc) (γga γcl : GName), lessorPinAll γl lp γga γcl γr)

instance lessorPinR_persistent (γl : GName) (γr : LessorRdNames) :
    Persistent (lessorPinR (GF := GF) γl γr) := by
  unfold lessorPinR; infer_instance

/-- The time names `γt` are the lessor `γl`'s (persistent). -/
def lessorPinT (γl : GName) (γt : LessorTimeNames) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ ⌜lrnTime γr = γt⌝)

instance lessorPinT_persistent (γl : GName) (γt : LessorTimeNames) :
    Persistent (lessorPinT (GF := GF) γl γt) := by
  unfold lessorPinT; infer_instance

omit package_sem in
instance lessorPinT_timeless (γl : GName) (γt : LessorTimeNames) :
    Timeless (lessorPinT (GF := GF) γl γt) := by
  unfold lessorPinT lessorPinR; infer_instance

/-- (nx, D1, coordinator-E #84 7637478512) **The lessor `γl`'s no-expiry bit is `b`** (persistent): its time names'
`nx`, through the pin. -/
def lessorNx (γl : GName) (b : Bool) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ ⌜γt.nx = b⌝)

instance lessorNx_persistent (γl : GName) (b : Bool) : Persistent (lessorNx (GF := GF) γl b) := by
  unfold lessorNx; infer_instance

/-- (#90 lease-timing, D1a P3a2a) **The lessor `γl`'s cap bit is `b`** (persistent): its time names' `cap`, through
the pin (`lessorNx`'s pattern). -/
def lessorCap (γl : GName) (b : Bool) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ ⌜γt.cap = b⌝)

instance lessorCap_persistent (γl : GName) (b : Bool) : Persistent (lessorCap (GF := GF) γl b) := by
  unfold lessorCap; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]


/-- The lessor of `γl` is at `lp` (persistent). -/
def lessorPin (γl : GName) (lp : Loc) : IProp GF :=
  iprop(∃ γga γcl : GName, lessorPinG γl lp γga γcl)

instance lessorPin_persistent (γl : GName) (lp : Loc) : Persistent (lessorPin (GF := GF) γl lp) := by
  unfold lessorPin; infer_instance

/-- What a lease's lock `l.mu` guards: half of its item set (unit T3, L2b, 2026-10-25: the other
half is the lease owner's, `leaseItemsOwn`, so that `Keys()` under the read lock returns the set
the owner knows) and (Part B, 2026-10-31) the lease's element of the lessor `γl`'s item sets' map
at the same set, so that `Keys()` under a reader's read lock returns the set the lessor's history
records (`lessorRdInv`). -/
def leaseItems (γl : GName) (l : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (sm : Loc) (S : GMap LeaseItem Unit) (γr : LessorRdNames), lessorPinR γl γr ∗
    lsF go!"itemSet" l ↦{DFrac.own q.half} sm ∗ sm ↦${DFrac.own q.half} S ∗
    ghostMapElem γr.2.1 l (DFrac.own q) S)

/-- `Unit` values are equal (the item sets' values). -/
instance unit_intoValInj : go.IntoValInj Unit where
  intoVal_inj x y _ := by cases x; cases y; rfl

/-- **The item set `S` of the lease `id` is what the item map `I` attaches to it** (unit T3,
L2b). -/
def itemsFor (I : GMap LeaseItem w64) (id : w64) (S : GMap LeaseItem Unit) : Prop :=
  ∀ it : LeaseItem, S.lookup it = some () ↔ I.lookup it = some id

/-- `m` with every key of `xs` set to `v` (the item map and set after `Attach`'s loop). -/
def insertAll {K V : Type} [DecidableEq K] (m : GMap K V) (xs : List K) (v : V) : GMap K V :=
  xs.foldl (fun m k => m.insert k v) m

/-- `m` without the keys of `xs` (the item map and set after `Detach`'s loop). -/
def deleteAll {K V : Type} [DecidableEq K] (m : GMap K V) (xs : List K) : GMap K V :=
  xs.foldl (fun m k => m.delete k) m

theorem insertAll_lookup {K V : Type} [DecidableEq K] (m : GMap K V) (xs : List K) (v : V)
    (k : K) : (insertAll m xs v).lookup k = if k ∈ xs then some v else m.lookup k := by
  induction xs generalizing m with
  | nil => simp [insertAll]
  | cons x xs ih =>
    have h : insertAll m (x :: xs) v = insertAll (m.insert x v) xs v := rfl
    rw [h, ih]
    rw [GMap.lookup_insert_eq_iff]
    by_cases hk : k ∈ xs
    · simp [hk]
    · by_cases hx : x = k
      · subst hx; simp [hk]
      · simp [hk, hx, Ne.symm hx]

theorem deleteAll_lookup {K V : Type} [DecidableEq K] (m : GMap K V) (xs : List K) (k : K) :
    (deleteAll m xs).lookup k = if k ∈ xs then none else m.lookup k := by
  induction xs generalizing m with
  | nil => simp [deleteAll]
  | cons x xs ih =>
    have h : deleteAll m (x :: xs) = deleteAll (m.delete x) xs := rfl
    rw [h, ih]
    rw [GMap.lookup_delete_iff]
    by_cases hk : k ∈ xs
    · simp [hk]
    · by_cases hx : x = k
      · subst hx; simp [hk]
      · simp [hk, hx, Ne.symm hx]

/-- **Every key of the item map `I` is shorter than `2 ^ 63 - 1` bytes** (the lease-keys plan, Q4
(b), 2026-10-31): what the auth store's checks take of each key `Keys()` returns
(`IsPutPermitted`); a key gets it from the request that put it (`Attach`'s premise). -/
def itemKeysShort (I : GMap LeaseItem w64) : Prop :=
  ∀ (it : LeaseItem) (id : w64), I.lookup it = some id → (it.Key'.length : Int) < 2 ^ 63 - 1

/-- A map whose keys are keys of `I` keeps `I`'s short keys. -/
theorem itemKeysShort_of_sub {I J : GMap LeaseItem w64}
    (h : ∀ (it : LeaseItem) (id : w64), J.lookup it = some id → ∃ id', I.lookup it = some id')
    (hI : itemKeysShort I) : itemKeysShort J := by
  intro it id hj
  obtain ⟨id', h'⟩ := h it id hj
  exact hI it id' h'

/-- `Detach`'s item map keeps the short keys. -/
theorem itemKeysShort_deleteAll (I : GMap LeaseItem w64) (xs : List LeaseItem)
    (hI : itemKeysShort I) : itemKeysShort (deleteAll I xs) := by
  apply itemKeysShort_of_sub _ hI
  intro it id h
  rw [deleteAll_lookup] at h
  by_cases hi : it ∈ xs
  · simp [hi] at h
  · simp only [hi, ↓reduceIte] at h; exact ⟨id, h⟩

/-- `Attach`'s item map of short keys, from short items. -/
theorem itemKeysShort_insertAll (I : GMap LeaseItem w64) (xs : List LeaseItem) (v : w64)
    (hI : itemKeysShort I) (hxs : ∀ it ∈ xs, (it.Key'.length : Int) < 2 ^ 63 - 1) :
    itemKeysShort (insertAll I xs v) := by
  intro it id h
  rw [insertAll_lookup] at h
  by_cases hi : it ∈ xs
  · exact hxs it hi
  · simp only [hi, ↓reduceIte] at h; exact hI it id h

/-- **A sum over a list without repeats is at most the sum over a list without repeats holding
its elements** (C′ step 2, #90, 2026-12-09: the item map's cost bounds that of any of its keys). -/
theorem sum_map_le_of_nodup_subset {α : Type} [DecidableEq α] (f : α → Nat) {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hs : ∀ a ∈ l1, a ∈ l2) :
    (l1.map f).sum ≤ (l2.map f).sum := by
  have hnd : (l1 ++ l2.filter (fun a => a ∉ l1)).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, h2.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2 ha
  have hp : l2.Perm (l1 ++ l2.filter (fun a => a ∉ l1)) := by
    rw [List.perm_ext_iff_of_nodup h2 hnd]
    intro a
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro ha
      by_cases h : a ∈ l1
      · exact Or.inl h
      · exact Or.inr ⟨ha, h⟩
    · rintro (h | ⟨h, -⟩)
      · exact hs a h
      · exact h
  rw [(hp.map f).sum_nat, List.map_append, List.sum_append]
  omega

/-- **A key's cost** (C′ step 2, #90, 2026-12-09): `2 + 2·len`. At most the counted steps the store
pays to make the key (`string(key)`, a loop over its bytes: step 1's Perennial lemma), and at least
the key's record in a response's `repeated bytes` field (`1 + varint(len) + len`:
`EtcdPb.bytesRepSize_le_costs`). -/
def keyCost (k : GoString) : Nat := 2 + 2 * k.length

/-- The keys' costs, summed. -/
def keysCost (ks : List GoString) : Nat := (ks.map keyCost).sum

/-- **The item map's cost**: its keys' costs, summed (each item once). -/
def itemCost (I : GMap LeaseItem w64) : Nat := (I.domList.map fun it => keyCost it.Key').sum

/-- **The item map's cost fact** (C′ step 2, #90, 2026-12-09): the cost is below the receipt bound `N`
(`receiptBound GF`; the store's receipts pay it, `itemCostRcpt`), and below `2^62` (so that the
per-key `itemKeysShort` follows with no premise on `N`: `itemKeysShort_of_cost`). It is to replace
`itemKeysShort` in the lessor's facts (`histOk`, `leaseClosers`, `leaseKeysFrom`) and `Attach`'s per-key
premise once the store pays it (C′ step 3: `notes/specs-only/ledger.md`, 2026-12-09). -/
def itemCostLt (N : Nat) (I : GMap LeaseItem w64) : Prop :=
  itemCost I < N ∧ itemCost I < 2 ^ 62

/-- Distinct keys make distinct items. -/
theorem nodup_map_leaseItem (ks : List GoString) (hnd : ks.Nodup) : (ks.map LeaseItem.mk).Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
    obtain ⟨k', hk', e⟩ := List.mem_map.1 hm
    injection e with e
    subst e; exact hk'

/-- Distinct keys of `I` cost at most `I`. -/
theorem keysCost_le_itemCost (I : GMap LeaseItem w64) (ks : List GoString) (hnd : ks.Nodup)
    (h : ∀ k ∈ ks, (I.lookup ⟨k⟩).isSome) : keysCost ks ≤ itemCost I := by
  have hnd' := nodup_map_leaseItem ks hnd
  have := sum_map_le_of_nodup_subset (fun it : LeaseItem => keyCost it.Key') hnd'
    (GMap.nodup_dom_list I) (fun it hit => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hit
      exact (GMap.mem_dom_list I _).2 (h k hk))
  simp only [List.map_map] at this
  exact this

/-- One key of `I` costs at most `I`. -/
theorem keyCost_le_itemCost (I : GMap LeaseItem w64) (it : LeaseItem) (id : w64)
    (h : I.lookup it = some id) : keyCost it.Key' ≤ itemCost I := by
  have := keysCost_le_itemCost I [it.Key'] (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
    (fun k hk => by
      rw [List.mem_singleton] at hk; subst hk
      show (I.lookup it).isSome; rw [h]; rfl)
  simpa [keysCost] using this

/-- **The cost fact gives the short keys.** -/
theorem itemKeysShort_of_cost {N : Nat} {I : GMap LeaseItem w64} (h : itemCostLt N I) :
    itemKeysShort I := by
  intro it id hl
  have h1 := keyCost_le_itemCost I it id hl
  have h2 := h.2
  unfold keyCost at h1
  have e : (2 : Nat) ^ 62 = 4611686018427387904 := by rfl
  omega

/-- A map whose keys are keys of `I` costs at most `I`. -/
theorem itemCost_le_of_sub {I J : GMap LeaseItem w64}
    (h : ∀ (it : LeaseItem) (id : w64), J.lookup it = some id → ∃ id', I.lookup it = some id') :
    itemCost J ≤ itemCost I := by
  apply sum_map_le_of_nodup_subset _ (GMap.nodup_dom_list J) (GMap.nodup_dom_list I)
  intro it hit
  rw [GMap.mem_dom_list] at hit ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hit
  obtain ⟨v', hv'⟩ := h it v hv
  exact Option.isSome_iff_exists.2 ⟨v', hv'⟩

/-- A map whose keys are keys of `I` keeps `I`'s cost fact. -/
theorem itemCostLt_of_sub {N : Nat} {I J : GMap LeaseItem w64}
    (h : ∀ (it : LeaseItem) (id : w64), J.lookup it = some id → ∃ id', I.lookup it = some id')
    (hI : itemCostLt N I) : itemCostLt N J := by
  have := itemCost_le_of_sub h
  exact ⟨Nat.lt_of_le_of_lt this hI.1, Nat.lt_of_le_of_lt this hI.2⟩

/-- `Detach`'s item map costs at most the item map. -/
theorem itemCost_deleteAll_le (I : GMap LeaseItem w64) (xs : List LeaseItem) :
    itemCost (deleteAll I xs) ≤ itemCost I := by
  apply itemCost_le_of_sub
  intro it id h
  rw [deleteAll_lookup] at h
  by_cases hi : it ∈ xs
  · simp [hi] at h
  · simp only [hi, ↓reduceIte] at h; exact ⟨id, h⟩

/-- `Detach`'s item map keeps the cost fact. -/
theorem itemCostLt_deleteAll {N : Nat} (I : GMap LeaseItem w64) (xs : List LeaseItem)
    (hI : itemCostLt N I) : itemCostLt N (deleteAll I xs) := by
  have := itemCost_deleteAll_le I xs
  exact ⟨Nat.lt_of_le_of_lt this hI.1, Nat.lt_of_le_of_lt this hI.2⟩

/-- Setting one item adds at most its key's cost. -/
theorem itemCost_insert_le (I : GMap LeaseItem w64) (it : LeaseItem) (v : w64) :
    itemCost (I.insert it v) ≤ itemCost I + keyCost it.Key' := by
  unfold itemCost
  have hnd := GMap.nodup_dom_list I
  have hlk : ∀ a, it ≠ a → (I.insert it v).lookup a = I.lookup a := fun a e => by
    show (if it = a then some v else I.lookup a) = I.lookup a
    simp only [e, ↓reduceIte]
  by_cases hk : (I.lookup it).isSome
  · have := sum_map_le_of_nodup_subset (fun it : LeaseItem => keyCost it.Key')
      (GMap.nodup_dom_list (I.insert it v)) hnd (fun a ha => by
        rw [GMap.mem_dom_list] at ha ⊢
        by_cases e : it = a
        · subst e; exact hk
        · rw [← hlk a e]; exact ha)
    omega
  · have hnd' : (it :: I.domList).Nodup :=
      List.nodup_cons.2 ⟨fun h => hk ((GMap.mem_dom_list I it).1 h), hnd⟩
    have := sum_map_le_of_nodup_subset (fun it : LeaseItem => keyCost it.Key')
      (GMap.nodup_dom_list (I.insert it v)) hnd' (fun a ha => by
        rw [GMap.mem_dom_list] at ha
        by_cases e : it = a
        · subst e; exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          rw [GMap.mem_dom_list, ← hlk a e]; exact ha)
    simp only [List.map_cons, List.sum_cons] at this
    omega

/-- **`Attach`'s item map costs at most the item map and the new items' keys** (what the store's
receipt for `string(key)` pays: `itemCostRcpt_attach`). -/
theorem itemCost_insertAll_le (I : GMap LeaseItem w64) (xs : List LeaseItem) (v : w64) :
    itemCost (insertAll I xs v) ≤ itemCost I + keysCost (xs.map (·.Key')) := by
  induction xs generalizing I with
  | nil => simp [insertAll, keysCost]
  | cons x xs ih =>
    have e : insertAll I (x :: xs) v = insertAll (I.insert x v) xs v := rfl
    rw [e]
    have h1 := ih (I.insert x v)
    have h2 := itemCost_insert_le I x v
    simp only [keysCost, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega

/-- The empty item map costs nothing. -/
theorem itemCost_empty : itemCost (∅ : GMap LeaseItem w64) = 0 := by
  have h : (∅ : GMap LeaseItem w64).domList = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro it hit
    have h1 := (GMap.mem_dom_list _ it).1 hit
    exact Bool.false_ne_true h1
  unfold itemCost; rw [h]; rfl

/-- The empty item map has the cost fact (at a positive bound). -/
theorem itemCostLt_empty {N : Nat} (hN : 0 < N) : itemCostLt N (∅ : GMap LeaseItem w64) := by
  unfold itemCostLt; rw [itemCost_empty]; exact ⟨hN, by decide⟩

/-! ### The lessor from a reader (the lease-keys plan, Part B, 2026-10-31)

A goroutine other than the lease owner (the server's API layer: `checkLeaseRenew`, ...) looks a
lease up and reads its keys. What it learns is stated over the **history** of the lessor's
snapshots (lease map, item map), which the owner appends to at each change, under `le.mu`'s write
lock: a reader with a lower bound `m` of the history (`lessorLb`) finds the lease map of an index
`≥ m` (`leaseLiveFrom`, `leaseAbsentFrom`), and the keys of a lease `l` of `id` at an index `≥ m`
where the lease map has `l` (`leaseKeysFrom`): each `*Lease`'s item set is its id's items at the
last index the lease map has it (`setsOk`; frozen at its revocation: Go's `Revoke` does not clear
`l.itemSet`, and the id can be granted again). -/

/-- **`l` is the lease of `id` at the index `i` of `hs`, and at no later index.** -/
def lastLiveAt (hs : List LSnap) (id : w64) (l : Loc) (i : Nat) : Prop :=
  (∃ σ, hs[i]? = some σ ∧ σ.1.lookup id = some l) ∧
    ∀ (j : Nat) (σ : LSnap), i < j → hs[j]? = some σ → σ.1.lookup id ≠ some l

/-- **Every `*Lease` of the history is the lease of one id.** -/
def oneIdPerLease (hs : List LSnap) : Prop :=
  ∀ (i j : Nat) (σ τ : LSnap) (id id' : w64) (l : Loc), hs[i]? = some σ → hs[j]? = some τ →
    σ.1.lookup id = some l → τ.1.lookup id' = some l → id = id'

/-- **The item sets agree with the history**: every lease of the history has a set (so a `*Lease`
`Grant` has just made, not in the map `Sm`, is in no snapshot: the Probe, 2026-10-31); and each
`*Lease`'s set is its id's items at the last index the lease map has it, or, if no lease map of the
history has it yet, empty (`Grant` registers a new lease's empty set when it makes the lease's
lock, before it takes `le.mu` and puts the lease in the map; a lease `Grant` then refuses,
`ErrLeaseExists`, stays there, never live). -/
def setsOk (hs : List LSnap) (Sm : GMap Loc (GMap LeaseItem Unit)) : Prop :=
  (∀ (i : Nat) (σ : LSnap) (id : w64) (l : Loc), hs[i]? = some σ → σ.1.lookup id = some l →
    (Sm.lookup l).isSome) ∧
  ∀ (l : Loc) (S : GMap LeaseItem Unit), Sm.lookup l = some S →
    ((∀ (i : Nat) (σ : LSnap) (id : w64), hs[i]? = some σ → σ.1.lookup id ≠ some l) ∧ S = ∅) ∨
    ∃ (id : w64) (i : Nat) (σ : LSnap), lastLiveAt hs id l i ∧ hs[i]? = some σ ∧ itemsFor σ.2.1 id S

/-- **The history's facts**: not empty, each lease under one id, every snapshot's item map's cost
below `N` (C′: `itemCostLt`, in place of its keys short; the invariant's `N` is `receiptBound GF`). -/
def histOk (N : Nat) (hs : List LSnap) : Prop :=
  hs ≠ [] ∧ oneIdPerLease hs ∧ ∀ σ ∈ hs, itemCostLt N σ.2.1

/-- **No lease leaves the history's lease maps** (the lease-grant plan's D2, 2026-11-02): an id
live at an index is live at every later one (the monotone mode's invariant: `lessorRdBody`). -/
def histMono (hs : List LSnap) : Prop :=
  ∀ (i j : Nat) (σ τ : LSnap) (id : w64), i ≤ j → hs[i]? = some σ → hs[j]? = some τ →
    (σ.1.lookup id).isSome → (τ.1.lookup id).isSome

/-- **`id` is live at some index of the history** (the lease-expiry plan's E3 (c), 2026-11-05): an
id the lessor ever had. -/
def everIn (hs : List LSnap) (id : w64) : Prop :=
  ∃ (i : Nat) (σ : LSnap), hs[i]? = some σ ∧ (σ.1.lookup id).isSome

/-- **Each id is live over an interval of the history** (E3 (c); ids only since the lease-expiry
plan's S2–S4, Q-S4 (A), 2026-11-05, which dropped "with one `*Lease`": `Recover` replaces a live
id's `*Lease` by a new one): an id live at `i` and at `k ≥ i` is live at every index between. What
`Grant` keeps by granting only an id the history never had (or, monotone, one not live:
`histMono`), `Revoke` by removing, `Attach`/`Detach` by keeping the lease map, `Recover` by
recovering only ids the history never had or the last snapshot has. -/
def histOnce (hs : List LSnap) : Prop :=
  ∀ (i j k : Nat) (σ τ ρ : LSnap) (id : w64), i ≤ j → j ≤ k →
    hs[i]? = some σ → hs[j]? = some τ → hs[k]? = some ρ →
    (σ.1.lookup id).isSome → (ρ.1.lookup id).isSome → (τ.1.lookup id).isSome

/-- **The snapshot `σ` has the id `id`** (E3 (c)): live in its lease map, or attached to an item
by its item map. -/
def snapHas (σ : LSnap) (id : w64) : Prop :=
  (σ.1.lookup id).isSome ∨ ∃ it : LeaseItem, σ.2.1.lookup it = some id

/-- **Every id of the history is in `U`** (E3 (c)): every id a snapshot has (`snapHas`). -/
def histIn (hs : List LSnap) (U : List w64) : Prop :=
  ∀ (i : Nat) (σ : LSnap) (id : w64), hs[i]? = some σ → snapHas σ id → id ∈ U

/-- **Every id of `U` is an id of the history** (the lease-expiry plan's S2–S4 Probe, 2026-11-05;
`histIn`'s converse, approved with Q-S7): with `histMono`, in the monotone mode every id the lessor
ever had is live in its last snapshot (`ever_live_mono`), which `Recover`'s ever-set premise
takes. `Grant` keeps it (its id is in the new snapshot), `Recover` too (its records' ids are in
the recovered one); the others leave `U` and only append. -/
def histCover (hs : List LSnap) (U : List w64) : Prop := ∀ u ∈ U, everIn hs u

theorem everIn_snoc_of {hs : List LSnap} {id : w64} (σ : LSnap) (h : everIn hs id) :
    everIn (hs ++ [σ]) id := by
  obtain ⟨i, τ, hi, hl⟩ := h
  have hlt : i < hs.length := (List.getElem?_eq_some_iff.1 hi).1
  exact ⟨i, τ, by rw [List.getElem?_append_left hlt]; exact hi, hl⟩

theorem everIn_last (hs : List LSnap) (σ : LSnap) (id : w64) (h : (σ.1.lookup id).isSome) :
    everIn (hs ++ [σ]) id :=
  ⟨hs.length, σ, by simp, h⟩

theorem histCover_snoc {hs : List LSnap} {U : List w64} (σ : LSnap) (h : histCover hs U) :
    histCover (hs ++ [σ]) U := fun u hu => everIn_snoc_of σ (h u hu)

/-! ### Windows (auth-lease S4 item 7b, 2026-11-17)

The apply loop opens a *window* per entry, `(start, T)`: `start` the history's last index when it opens, `T` the
item map of the model after the entry. Every snapshot pushed while the window is open is *stable*: an item that the
start snapshot already has at its target keeps it (`winStable`). The pushers that change items (`Attach`, `Detach`)
take `winStep`: every item at its target stays there. The windows' list also records *free* markers
(`(start, none)`): the owner drops to no window (`leaseOwn`, for `Recover`/`Restore`) only through one (`win_free`),
so the windows cover every index from the first one's start, contiguously (`winEnd`). -/

/-- **A window**: its start index and its target item map. -/
abbrev LWin := Nat × GMap LeaseItem w64

/-- **An entry of the windows' list**: a window's start and target, or a free marker's start (`none`). -/
abbrev LWinRec := Nat × Option (GMap LeaseItem w64)

/-- **The open window of the windows' list**: its last entry, if it is a window. -/
def lastWin (ws : List LWinRec) : Option LWin :=
  match ws.getLast? with
  | some (s, some T) => some (s, T)
  | _ => none

/-- **A step from the item map `I` to `I'` within the window `w`**: every item at the window's target stays there
(`True` with no window). (So `put`'s `Detach` then `Attach` of a key moving to its target are both steps.) -/
def winStep (w : Option LWin) (I I' : GMap LeaseItem w64) : Prop :=
  ∀ v : LWin, w = some v → ∀ k : LeaseItem, I.lookup k = v.2.lookup k → I'.lookup k = v.2.lookup k

/-- **The index `j` of `hs` is stable in the window `(s, T)`**: every item at its target in the snapshot `s` is at
its target in the snapshot `j`. -/
def winStable (hs : List LSnap) (s : Nat) (T : GMap LeaseItem w64) (j : Nat) : Prop :=
  ∀ σs σj : LSnap, hs[s]? = some σs → hs[j]? = some σj →
    ∀ k : LeaseItem, σs.2.1.lookup k = T.lookup k → σj.2.1.lookup k = T.lookup k

/-- **The last index of the `n`-th entry's range**: the next entry's start, or the history's last index. -/
def winEnd (hs : List LSnap) (ws : List LWinRec) (n : Nat) : Nat :=
  match ws[n + 1]? with
  | some r => r.1
  | none => hs.length - 1

/-- **The windows' list agrees with the history**: every start an index of it, the starts in order, and (F1,
2026-11-17: pairwise) every index `j'` of a window's range stable from every earlier index `j` of it (an item at its
target at `j` is at it at `j'`). -/
def winsOk (hs : List LSnap) (ws : List LWinRec) : Prop :=
  (∀ (n : Nat) (r : LWinRec), ws[n]? = some r → r.1 < hs.length) ∧
  (∀ (n : Nat) (r r' : LWinRec), ws[n]? = some r → ws[n + 1]? = some r' → r.1 ≤ r'.1) ∧
  ∀ (n s : Nat) (T : GMap LeaseItem w64) (j j' : Nat), ws[n]? = some (s, some T) → s ≤ j → j ≤ j' →
    j' ≤ winEnd hs ws n → winStable hs j T j'

/-- **Every item of the snapshot `σ` is on a live lease** (its lease map has the item's id). -/
def itemsLive (σ : LSnap) : Prop :=
  ∀ (it : LeaseItem) (id : w64), σ.2.1.lookup it = some id → (σ.1.lookup id).isSome

theorem winsOk_nil (hs : List LSnap) : winsOk hs [] :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩

theorem winStep_same (w : Option LWin) (I : GMap LeaseItem w64) : winStep w I I :=
  fun _ _ _ h => h

theorem winStep_trans {w : Option LWin} {I I' I'' : GMap LeaseItem w64} (h1 : winStep w I I')
    (h2 : winStep w I' I'') : winStep w I I'' :=
  fun v hv k hk => h2 v hv k (h1 v hv k hk)

theorem winStep_none (I I' : GMap LeaseItem w64) : winStep none I I' :=
  fun _ h => by cases h

/-- **A move from the item map `I` to `I'` toward the window `w`'s target**: every item it changes goes to the
target (`True` with no window). The callers above the lessor (mvcc's writes, the txn layer) take it; it gives the
lessor's `winStep` for each of the `Detach`/`Attach` calls the move makes (`winStep_pre`, `winStep_post`). -/
def winMove (w : Option LWin) (I I' : GMap LeaseItem w64) : Prop :=
  ∀ v : LWin, w = some v → ∀ k : LeaseItem, I.lookup k ≠ I'.lookup k → I'.lookup k = v.2.lookup k

theorem winMove_none (I I' : GMap LeaseItem w64) : winMove none I I' :=
  fun _ h => by cases h

theorem winMove_same (w : Option LWin) (I : GMap LeaseItem w64) : winMove w I I :=
  fun _ _ _ h => absurd rfl h

/-- A move is a step. -/
theorem winStep_of_move {w : Option LWin} {I I' : GMap LeaseItem w64} (h : winMove w I I') :
    winStep w I I' := fun v hv k hk => by
  by_cases hc : I.lookup k = I'.lookup k
  · rw [← hc]; exact hk
  · exact h v hv k hc

/-- **A step to an intermediate map `J` of a move `I → I'`**: `J` changes only items the move changes. -/
theorem winStep_pre {w : Option LWin} {I J I' : GMap LeaseItem w64} (h : winMove w I I')
    (hJ : ∀ k : LeaseItem, J.lookup k ≠ I.lookup k → I.lookup k ≠ I'.lookup k) : winStep w I J :=
  fun v hv k hk => by
  by_cases hc : J.lookup k = I.lookup k
  · rw [hc]; exact hk
  · have h1 := hJ k hc
    exact absurd (hk.trans (h v hv k h1).symm) h1

/-- **A step from an intermediate map `J` of a move `I → I'`**: `J` differs from `I'` only on items the move
changes. -/
theorem winStep_post {w : Option LWin} {I J I' : GMap LeaseItem w64} (h : winMove w I I')
    (hJ : ∀ k : LeaseItem, J.lookup k ≠ I'.lookup k → I.lookup k ≠ I'.lookup k) : winStep w J I' :=
  fun v hv k hk => by
  by_cases hc : J.lookup k = I'.lookup k
  · rw [← hc]; exact hk
  · exact h v hv k (hJ k hc)

/-- **A move through a map between its ends** (each item at its start or its end value): the first part. -/
theorem winMove_between_left {w : Option LWin} {I J I' : GMap LeaseItem w64} (h : winMove w I I')
    (hJ : ∀ k : LeaseItem, J.lookup k = I.lookup k ∨ J.lookup k = I'.lookup k) : winMove w I J :=
  fun v hv k hk => by
  rcases hJ k with h1 | h1
  · exact absurd h1.symm hk
  · rw [h1]; exact h v hv k (by rw [← h1]; exact hk)

/-- **A move through a map between its ends**: the second part. -/
theorem winMove_between_right {w : Option LWin} {I J I' : GMap LeaseItem w64} (h : winMove w I I')
    (hJ : ∀ k : LeaseItem, J.lookup k = I.lookup k ∨ J.lookup k = I'.lookup k) : winMove w J I' :=
  fun v hv k hk => by
  rcases hJ k with h1 | h1
  · exact h v hv k (by rw [← h1]; exact hk)
  · exact absurd h1 hk

/-- **Items the window `w` drops**: every item of `I` that `sel` selects has no target lease (`True` with no
window). A range delete takes it for its range (mvcc's `Txn.DeleteRange.contract`): its keys are selected, so the
delete is a move (`winMove_of_drops`) whichever keys it finds. -/
def winDrops (w : Option LWin) (I : GMap LeaseItem w64) (sel : LeaseItem → Prop) : Prop :=
  ∀ v : LWin, w = some v → ∀ it : LeaseItem, sel it → I.lookup it ≠ none → v.2.lookup it = none

theorem winDrops_none (I : GMap LeaseItem w64) (sel : LeaseItem → Prop) : winDrops none I sel :=
  fun _ h => by cases h

/-- **Removing selected items is a move** when the window drops them. -/
theorem winMove_of_drops {w : Option LWin} {I J : GMap LeaseItem w64} {sel : LeaseItem → Prop}
    (h : winDrops w I sel) (hJ : ∀ it : LeaseItem, J.lookup it = I.lookup it ∨ (J.lookup it = none ∧ sel it)) :
    winMove w I J := fun v hv it hit => by
  rcases hJ it with h1 | ⟨h1, hs⟩
  · exact absurd h1.symm hit
  · rw [h1]; exact (h v hv it hs (by rw [h1] at hit; exact hit)).symm

def lessorRdN : Namespace := nroot .@ "lessor_rd"

/-- **The requested TTLs `Q` bound the history's TTLs from below** (the lease-expiry plan's S2–S4,
Q-S6 (A-ii), 2026-11-05): wherever a snapshot has a live id with a TTL, the TTL is at least the
id's requested TTL (`Grant` raises a request to the member's minimum, `Recover` a record's TTL to
it; neither lowers one); and `Q` has only ids the history had (so `Grant`'s fresh id is not in it). -/
def reqOk (hs : List LSnap) (Q : GMap w64 w64) : Prop :=
  (∀ (i : Nat) (σ : LSnap) (id t r : w64), hs[i]? = some σ → (σ.1.lookup id).isSome →
    σ.2.2.lookup id = some t → Q.lookup id = some r → sint.Z r ≤ sint.Z t) ∧
  ∀ (id r : w64), Q.lookup id = some r → everIn hs id

/-- (#90 pg53, S8c; route (A) of ledger pg50, #84 7605693646) **The lessor `γl`'s lease `id` has TTL `t`**
(seconds; persistent): the lessor's TTL pin holds of the `ttl` field it wrote for `id` (`Grant`, `NewLessor`'s
recovery, `Recover`), kept for every live lease and returned by `Renew`. Not one per id: the pin is the tie. -/
def ttlRec (γl : GName) (id : w64) (t : Int) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (Φ : GName × w64 × Int → IProp GF), lessorPinT γl γt ∗
    savedPredOwn γt.wt DFrac.discard Φ ∗ □ Φ (γl, id, t))

instance ttlRec_persistent (γl : GName) (id : w64) (t : Int) : Persistent (ttlRec (GF := GF) γl id t) := by
  unfold ttlRec; infer_instance

/-- (#90 pg86, W4; coordinator-E #84 7616100597, ledger pg86) **The lessor `γl`'s start pin holds of the epoch `ε`**
(persistent): what the creator's `Ws` says of a started epoch, recorded with every start (`lessorTimeInv`'s last
conjunct), as `ttlRec` is the TTL pin's. -/
def lessorWs (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (Φ : GName × Nat → IProp GF), lessorPinT γl γt ∗
    savedPredOwn γt.ws DFrac.discard Φ ∗ □ Φ (γl, ε))

instance lessorWs_persistent (γl : GName) (ε : Nat) : Persistent (lessorWs (GF := GF) γl ε) := by
  unfold lessorWs; infer_instance

/-- **The snapshot `σ`'s TTLs are its leases' `ttl` fields** (the lease-expiry plan's R5,
2026-11-04; persistent): it has a TTL exactly for its live ids, and each live lease's `ttl` field
holds it, read-only (`Grant` and `Recover` write the field before the lease enters the map, nothing
after); (#90 pg53 (B), S8c) and the lessor `γl`'s TTL record of the lease at it (`ttlRec`). -/
def ttlTie (γl : GName) (σ : LSnap) : IProp GF :=
  iprop(⌜∀ id : w64, (σ.2.2.lookup id).isSome ↔ (σ.1.lookup id).isSome⌝ ∗
    [∗map] id ↦ l ∈ σ.1, ∃ t : w64, ⌜σ.2.2.lookup id = some t⌝ ∗ lsF go!"ttl" l ↦□ t ∗
      ttlRec γl id (sint.Z t))

instance ttlTie_persistent (γl : GName) (σ : LSnap) : Persistent (ttlTie (GF := GF) γl σ) := by
  unfold ttlTie; infer_instance

/-- **`ttlTie`'s heap part** (timeless; #90 pg76): `ttlTie` without the TTL records, what the openings of the
readers' invariant read under its later (`ttlTies_heap`). -/
def ttlTieH (σ : LSnap) : IProp GF :=
  iprop(⌜∀ id : w64, (σ.2.2.lookup id).isSome ↔ (σ.1.lookup id).isSome⌝ ∗
    [∗map] id ↦ l ∈ σ.1, ∃ t : w64, ⌜σ.2.2.lookup id = some t⌝ ∗ lsF go!"ttl" l ↦□ t)

instance ttlTieH_persistent (σ : LSnap) : Persistent (ttlTieH (GF := GF) σ) := by
  unfold ttlTieH; infer_instance

instance ttlTieH_timeless (σ : LSnap) : Timeless (ttlTieH (GF := GF) σ) := by
  unfold ttlTieH
  have : Timeless (iprop([∗map] id ↦ l ∈ σ.1, ∃ t : w64, ⌜σ.2.2.lookup id = some t⌝ ∗
      lsF go!"ttl" l ↦□ t) : IProp GF) :=
    BigSepM.bigSepM_timeless fun {_} {_} _ => inferInstance
  infer_instance

instance ttlTiesH_timeless (hs : List LSnap) : Timeless ([∗list] σ ∈ hs, ttlTieH (GF := GF) σ) :=
  BigSepL.bigSepL_timeless fun _ => inferInstance

/-- **The timeless projection of a tie** (#90 pg76): its heap part. -/
theorem ttlTie_heap (γl : GName) (σ : LSnap) : ttlTie (GF := GF) γl σ ⊢ ttlTieH σ := by
  unfold ttlTie ttlTieH
  iintro ⟨%H, #Hm⟩
  isplitr
  · ipureintro; exact H
  iapply (BigSepM.bigSepM_mono (Φ := fun i x => (iprop(∃ t : w64, ⌜σ.2.2.lookup i = some t⌝ ∗
    lsF go!"ttl" x ↦□ t ∗ ttlRec γl i (sint.Z t)) : IProp GF)) ?_) $$ Hm
  intro i x _
  iintro ⟨%t, %ht, #H, -⟩
  iexists t; iframe H; ipureintro; exact ht

/-- **The history's ties under the readers' invariant's later give their heap parts** (#90 pg76): what
the openings that read the `ttl` fields strip (`#>`). -/
theorem ttlTies_heap (γl : GName) (hs : List LSnap) :
    (▷ [∗list] σ ∈ hs, ttlTie (GF := GF) γl σ) ⊢ ▷ [∗list] σ ∈ hs, ttlTieH σ :=
  later_mono (BigSepL.bigSepL_mono_of_forall (ttlTie_heap γl _))

/-- **The lessor's windows in its reader-side invariant** (auth-lease S4 item 7b, 2026-11-17): half of the windows'
list's authority, the list agreeing with the history `hs` (`winsOk`), and every snapshot's items on live leases. -/
def lessorWinBody (γr : LessorRdNames) (hs : List LSnap) : IProp GF :=
  iprop(∃ ws : List LWinRec, monoListAuthOwn γr.2.2.2.2.2.1 (1 : Qp).half ws ∗
    ⌜winsOk hs ws ∧ ∀ σ ∈ hs, itemsLive σ⌝)

instance lessorWinBody_timeless (γr : LessorRdNames) (hs : List LSnap) :
    Timeless (lessorWinBody (GF := GF) γr hs) := by
  unfold lessorWinBody; infer_instance

/-- **The lessor's reader-side invariant** at the names `γr`: a quarter of the history's
authority (`hs`; the owner holds half, `leaseClosers`, and `le.mu`'s invariant a quarter, so that
the owner appends holding the write lock), half of the item sets' map's authority (`Sm`; the owner
the other half), `setsOk` and `histOk`, and every `*Lease` of the item sets' map's `ID` (read-only:
so a `*Lease` `Grant` has just made, whose `ID` it owns, is not one of them); (the lease-grant
plan's D2, 2026-11-02) in the monotone mode (`γr.2.2.1`), `histMono`; (the lease-expiry plan's E3
(c), 2026-11-05) in both modes each id live over an interval of the history (`histOnce`), and
half of the ids the lessor ever had, `U` (the owner holds the other half, `leaseEver`), every id of
the history among them (`histIn`) and (the S2–S4 Probe, 2026-11-05) every one of them an id of the
history (`histCover`); (the lease-expiry plan's R5, 2026-11-04) every snapshot's TTLs
its leases' `ttl` fields (`ttlTie`); (the lease-expiry plan's S2–S4, Q-S6, 2026-11-05) the
authority of the requested TTLs' map `Q`, which bounds the history's TTLs from below (`reqOk`);
(auth-lease S4 item 7b, 2026-11-17) half of the windows' list's authority (`lessorWinBody`: the owner holds a
quarter, `leaseClosers`, and the tie a quarter, `lessorWinTie`), which agrees with the history (`winsOk`), and every
snapshot's items on live leases (`itemsLive`). -/
def lessorRdBody (γl : GName) (γr : LessorRdNames) : IProp GF :=
  iprop(∃ (hs : List LSnap) (Sm : GMap Loc (GMap LeaseItem Unit)),
    monoListAuthOwn γr.1 Qp.quarter hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗
    ⌜setsOk hs Sm ∧ histOk (receiptBound GF) hs⌝ ∗ ⌜γr.2.2.1 = true → histMono hs⌝ ∗
    (∃ U : List w64, dghostVar γr.2.2.2.1 (DFrac.own (1 : Qp).half) U ∗
      ⌜histOnce hs ∧ histIn hs U ∧ histCover hs U⌝) ∗
    ([∗list] σ ∈ hs, ttlTie γl σ) ∗
    ([∗map] l ↦ _S ∈ Sm, ∃ id : w64, lsF go!"ID" l ↦□ id) ∗ lessorWinBody γr hs ∗
    ∃ Q : GMap w64 w64, ghostMapAuth γr.2.2.2.2.1 (1 : Qp) Q ∗ ⌜reqOk hs Q⌝)

/-- The namespace of the lessor's reader pool. -/
def lessorPoolN : Namespace := nroot .@ "lessor_pool"

/-- **The lessor's reader pool's invariant** (lease-timing, 2026-12-08), for copies of `R` (the lessor's
reader slots, `lessorRdOf`): `threadPool.poolInvL`'s at level 0 (`b` copies lent, counted by
`ownTokAuth γp b`, their borrowers' level-0 tokens held; `m` copies left), made before the slots are
there (`NewLessor`) and stocked once (`lessorRdPool_make`): stocked, `threadBound GF ≤ b + m + 1` and the
flag `γs` at `true` for good; not yet, half of `γs` at `false` (the other half `lessorPoolAuth`'s).

It mirrors Perennial's `threadPool.poolInvL 0` (`Perennial/Proof/ThreadPool.lean:330` at the pin `8386854bd`)
conjunct for conjunct, but for the bound `⌜threadBound GF ≤ b + m + 1⌝`, which is guarded by the stock flag
(the unstocked disjunct lives only between `NewLessor` and `lessorRdPool_make`). The borrow and the counting use
Perennial's lemmas, as `threadPool`'s own proofs do: `ownTokAuth_S`/`ownTokAuth_delete_S`/`ownTokAuth_alloc`
(`Perennial/Proof/TokSet.lean:109`/`113`/`90`) for the loans' count, the `CombineSepGives` instance
`ownTokAuth_toks_combine_gives_as` (`TokSet.lean:53`: `ownTokAuth γ n ∗ ownToks γ m` gives `m ≤ n`) to bound
deposited loans by it, and `levelToks_add`/`levelToks_lt`/`levelToks_add_one_lt`
(`Perennial/GooseLang/Threads.lean:275`/`300`/`317`) to count level-0 tokens below `threadBound`
(`lessorRdPool_borrowLoan`, `leaseExp_borrow`). -/
def lessorPoolBody (γp γs : GName) (R : IProp GF) : IProp GF :=
  iprop(∃ (b m : Nat), ownTokAuth γp b ∗ levelToks 0 b ∗ ([∗list] _x ∈ List.replicate m (), R) ∗
    ((⌜threadBound GF ≤ b + m + 1⌝ ∗ dghostVar γs DFrac.discard true) ∨
      dghostVar γs (DFrac.own (1 : Qp).half) false))

/-! ### The lessor's time ghost (lease timing stage B, 2026-12-08; `notes/lease-stage-b.md` §1.2)

The ghost names `lrnTime γr` (`LessorTimeNames`), pinned with the lessor's other reader-side names:
- `ep`, the **promotion epoch** (a claim number; `monoNat`): half in `le.mu`'s resource (`lessorTimeMu`, a
  share of it at each lock fraction), half the apply thread's (`epochHalf`);
- `xh`, the **expiry histories** (lease id to the name of a `monoList XEntry`, discarded elements: one history
  per id, which is never granted twice), their authorities halved between `le.mu` and `lessorTimeInv`;
- `sl`, the **seals** (`(id, ε)` to the entry an `Expired` reading found past, persistent elements);
- `ee`, the **epochs' ends** (`ε` to `()`: owned while `ε` is the primary epoch, persistent once it ended);
- `es`, the **epochs' starts** (`ε` to the first reading's real time, monotonic value and `D`);
- `wv`, the **saved predicates** `W`, `Wp`, `Wg` the lessor's creator fixed (`NewLessor`), at the lessor's name. -/

end defs

/-! The time names' pins, the histories' bounds, the seals and the refresh tokens need only the global ghost state
(#90 pg6: the KV invariant, at `GooseGlobalGS`, holds the promises' invariant, which names `renewTok`). -/
section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The index `i` of the lessor `γl`'s history is the snapshot `σ`** (persistent). -/
def lessorAt (γl : GName) (i : Nat) (σ : LSnap) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ monoListIdxOwn γr.1 i σ)

instance lessorAt_persistent (γl : GName) (i : Nat) (σ : LSnap) :
    Persistent (lessorAt (GF := GF) γl i σ) := by
  unfold lessorAt; infer_instance

/-- **The apply thread's half of the lessor `γl`'s epoch**, at `ε` (exclusive). -/
def epochHalf (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ monoNatAuthOwn γt.ep (1 : Qp).half ε)

/-- `epochHalf` when the caller has one (`some ε`), nothing otherwise. -/
def epochHalfO (γl : GName) : Option Nat → IProp GF
  | none => iprop(True)
  | some ε => epochHalf γl ε

/-- **The lessor `γl`'s epoch has reached `ε`** (persistent). -/
def epochLb (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ monoNatLbOwn γt.ep ε)

instance epochLb_persistent (γl : GName) (ε : Nat) : Persistent (epochLb (GF := GF) γl ε) := by
  unfold epochLb; infer_instance

/-- **The epoch `ε` of the lessor `γl` is no longer primary** (persistent): its end's element, discarded
(`Demote` persists it; `NewLessor` gives it for `0`). -/
def epochEnded (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ ε ↪[γt.ee]□ ())

instance epochEnded_persistent (γl : GName) (ε : Nat) : Persistent (epochEnded (GF := GF) γl ε) := by
  unfold epochEnded; infer_instance

/-- **The lease `id`'s expiry history has reached `h`** (persistent). -/
def xhistLb (γl : GName) (id : w64) (h : List XEntry) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (γh : GName), lessorPinT γl γt ∗ id ↪[γt.xh]□ γh ∗ monoListLbOwn γh h)

instance xhistLb_persistent (γl : GName) (id : w64) (h : List XEntry) :
    Persistent (xhistLb (GF := GF) γl id h) := by
  unfold xhistLb; infer_instance

/-- **A share `q` of the lease `id`'s expiry history**, at `h`. -/
def xhistAuth (γl : GName) (id : w64) (q : Qp) (h : List XEntry) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (γh : GName), lessorPinT γl γt ∗ id ↪[γt.xh]□ γh ∗ monoListAuthOwn γh q h)

/-- **An `Expired` reading sealed the lease `id`'s segment `n` of epoch `ε` at the entry `x`** (persistent): `x`
was its last entry of `ε`, and the clock had passed it. (Ruling 2 of #90 7522595641: per segment, `segIdx`, so that
a re-grant of the revoked id in `ε` starts unsealed.) -/
def sealed (γl : GName) (id : w64) (ε n : Nat) (x : XEntry) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ (id, ε, n) ↪[γt.sl]□ x)

instance sealed_persistent (γl : GName) (id : w64) (ε n : Nat) (x : XEntry) :
    Persistent (sealed (GF := GF) γl id ε n x) := by
  unfold sealed; infer_instance

/-- **A refresh's token** (persistent): `x` is an entry of the lease `id`'s history, of epoch `ε`, a renewal's
or a grant's; (#90 r29) of the epoch's segment `n` (`segAt`), whose seal, if any, bounds it (`renewTok_le_seal`). -/
def renewTok (γl : GName) (id : w64) (ε n : Nat) (x : XEntry) : IProp GF :=
  iprop(∃ h : List XEntry, xhistLb γl id h ∗
    ⌜x ∈ segAt h ε n ∧ x.ep = ε ∧ (x.kind = .renew ∨ x.kind = .grant)⌝)

instance renewTok_persistent (γl : GName) (id : w64) (ε n : Nat) (x : XEntry) :
    Persistent (renewTok (GF := GF) γl id ε n x) := by
  unfold renewTok; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- The argument of the lessor's saved predicates: which one (`0` `W`, `1` `Wp`, `2` `Wg`), the lessor's
name, the ids (`Wp`'s and `Wg`'s the singleton of theirs), the epoch, and (`Wg`'s only, #90 pg89, ledger pg85 G1)
the grant's real-time lower bound `τ0`. -/
abbrev WArg := Nat × GName × List w64 × Nat × Rat

/-- The three predicates as one saved predicate. -/
def wvPred (W : GName → List w64 → Nat → IProp GF) (Wp : GName → w64 → Nat → IProp GF)
    (Wg : GName → w64 → Nat → Rat → IProp GF) : WArg → IProp GF :=
  fun a => match a.1 with
    | 0 => W a.2.1 a.2.2.1 a.2.2.2.1
    | 1 => Wp a.2.1 (a.2.2.1.headD 0) a.2.2.2.1
    | _ => Wg a.2.1 (a.2.2.1.headD 0) a.2.2.2.1 a.2.2.2.2

/-- `W` holds of fewer ids (`Revoke`'s obligation, [L3]). -/
def wvLaw (Φ : WArg → IProp GF) : Prop :=
  ∀ (γ : GName) (ids ids' : List w64) (ε : Nat), (∀ x ∈ ids', x ∈ ids) →
    Φ (0, γ, ids, ε, 0) ⊢ Φ (0, γ, ids', ε, 0)

/-- (#90 pg89, ledger pg88) **The `k`-th saved predicate of the lessor `γl` holds** of `ids` at `ε` and `τ`
(persistent). -/
def lessorWvAt (γl : GName) (k : Nat) (ids : List w64) (ε : Nat) (τ : Rat) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (Φ : WArg → IProp GF), lessorPinT γl γt ∗
    savedPredOwn γt.wv DFrac.discard Φ ∗ ⌜wvLaw Φ⌝ ∗ □ Φ (k, γl, ids, ε, τ))

instance lessorWvAt_persistent (γl : GName) (k : Nat) (ids : List w64) (ε : Nat) (τ : Rat) :
    Persistent (lessorWvAt (GF := GF) γl k ids ε τ) := by
  unfold lessorWvAt; infer_instance

/-- **The `k`-th saved predicate of the lessor `γl` holds** of `ids` at `ε`, at some `τ` (persistent). -/
def lessorWv (γl : GName) (k : Nat) (ids : List w64) (ε : Nat) : IProp GF :=
  iprop(∃ τ : Rat, lessorWvAt γl k ids ε τ)

instance lessorWv_persistent (γl : GName) (k : Nat) (ids : List w64) (ε : Nat) :
    Persistent (lessorWv (GF := GF) γl k ids ε) := by
  unfold lessorWv; infer_instance

/-- `W γl ids ε`: the live ids at the epoch `ε`. -/
abbrev lessorW (γl : GName) (ids : List w64) (ε : Nat) : IProp GF := lessorWvAt γl 0 ids ε 0
/-- `Wp γl id ε`: `id` live when the epoch `ε` began. -/
abbrev lessorWp (γl : GName) (id : w64) (ε : Nat) : IProp GF := lessorWvAt γl 1 [id] ε 0
/-- `Wg γl id ε τ0`: `id` granted after the epoch `ε` began, at a real time `≥ τ0` (#90 pg89, ledger pg85 G1). -/
abbrev lessorWg (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) : IProp GF := lessorWvAt γl 2 [id] ε τ0

/-- **The lessor `γl`'s saved predicates are `W`, `Wp`, `Wg`** (persistent; `NewLessor` pins them). -/
def lessorTimePins (γl : GName) (W : GName → List w64 → Nat → IProp GF)
    (Wp : GName → w64 → Nat → IProp GF) (Wg : GName → w64 → Nat → Rat → IProp GF) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ savedPredOwn γt.wv DFrac.discard (wvPred W Wp Wg))

instance lessorTimePins_persistent (γl : GName) (W : GName → List w64 → Nat → IProp GF)
    (Wp : GName → w64 → Nat → IProp GF) (Wg : GName → w64 → Nat → Rat → IProp GF) : Persistent (lessorTimePins (GF := GF) γl W Wp Wg) := by
  unfold lessorTimePins; infer_instance

/-- **The lessor `γl`'s TTL pin is `Wt`** (persistent; `NewLessor` pins it). -/
def lessorTtlPin (γl : GName) (Wt : GName → w64 → Int → IProp GF) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗
    savedPredOwn γt.wt DFrac.discard (fun a : GName × w64 × Int => Wt a.1 a.2.1 a.2.2))

instance lessorTtlPin_persistent (γl : GName) (Wt : GName → w64 → Int → IProp GF) :
    Persistent (lessorTtlPin (GF := GF) γl Wt) := by
  unfold lessorTtlPin; infer_instance

/-- (#90 pg86, W4; coordinator-E #84 7616100597, ledger pg86) **The lessor `γl`'s start pin is `Ws`** (persistent;
`NewLessor` pins it): every started epoch `ε` carries `Ws γl ε` (`lessorWs`). -/
def lessorStartPin (γl : GName) (Ws : GName → Nat → IProp GF) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗
    savedPredOwn γt.ws DFrac.discard (fun a : GName × Nat => Ws a.1 a.2))

instance lessorStartPin_persistent (γl : GName) (Ws : GName → Nat → IProp GF) :
    Persistent (lessorStartPin (GF := GF) γl Ws) := by
  unfold lessorStartPin; infer_instance

/-! ### LT, the lease-map tie (#90 keepAliveOnce chain; coordinator-E #84 7644658959; `/shared/tmp/lease-lt-design.md`)

Its names are the time names' `an`/`ψ` (pinned by `lessorPinT`). In `lessorMu` (LT A1), landed with the
domain-changing appenders' anchors (`Grant`, `Revoke`, `Recover`) and their callers' `ltOwn` (B8), as one branch step
(ledger "2026-12-12 keepAliveOnce chain", Sessions 12 and 14). -/

/-- An anchor `(j, a, D)`: the lessor's snapshot `j`, the raft index `a`, the lease domain `D`. -/
abbrev LtAnc := Nat × Nat × List w64

/-- The last anchor at or before snapshot `j`. -/
def ltLastAt (ans : List LtAnc) (j : Nat) : Option LtAnc := (ans.filter (fun x => decide (x.1 ≤ j))).getLast?

/-- **The pure tie**: anchors nonempty, `j` and `a` strictly increasing, every `j < |hs|`; every snapshot from the
first anchor on has the domain of the last anchor at or before it. -/
def ltOk (hs : List LSnap) (ans : List LtAnc) : Prop :=
  ans ≠ [] ∧ ans.Pairwise (fun x y => x.1 < y.1 ∧ x.2.1 < y.2.1) ∧ (∀ x ∈ ans, x.1 < hs.length) ∧
  ∀ j σ, hs[j]? = some σ → ∀ x, ltLastAt ans j = some x → ∀ id, (σ.1.lookup id).isSome ↔ id ∈ x.2.2

/-- **A certificate at `(a, D)`** (persistent; LT A1, ledger Session 14): the creator's saved predicate (`NewLessor`'s
`Ψ`) holds of `(a, D)`, a raft index and a lease domain. -/
def ltCertAt (γl : GName) (aD : Nat × List w64) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (Ψ : Nat × List w64 → IProp GF), lessorPinT γl γt ∗
    savedPredOwn γt.ψ DFrac.discard Ψ ∗ □ Ψ aD)

instance ltCertAt_persistent (γl : GName) (aD : Nat × List w64) : Persistent (ltCertAt (GF := GF) γl aD) := by
  unfold ltCertAt; infer_instance

/-- **An anchor's certificate** (persistent): `ltCertAt` at the anchor's `(a, D)`. -/
def ltCert (γl : GName) (x : LtAnc) : IProp GF := ltCertAt γl x.2

instance ltCert_persistent (γl : GName) (x : LtAnc) : Persistent (ltCert (GF := GF) γl x) := by
  unfold ltCert; infer_instance

/-- **The certificate predicate's handle** (persistent; `NewLessor`'s post): the lessor `γl`'s saved `Ψ`, with which
its holder makes certificates (`ltPsiPin_cert`). -/
def ltPsiPin (γl : GName) (Ψ : Nat × List w64 → IProp GF) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ savedPredOwn γt.ψ DFrac.discard Ψ)

instance ltPsiPin_persistent (γl : GName) (Ψ : Nat × List w64 → IProp GF) :
    Persistent (ltPsiPin (GF := GF) γl Ψ) := by
  unfold ltPsiPin; infer_instance

/-- **A certificate from the handle**: `Ψ` at `(a, D)` certifies it. -/
theorem ltPsiPin_cert (γl : GName) (Ψ : Nat × List w64 → IProp GF) (aD : Nat × List w64) :
    ltPsiPin (GF := GF) γl Ψ ∗ □ Ψ aD ⊢ ltCertAt γl aD := by
  unfold ltPsiPin ltCertAt
  iintro ⟨⟨%γt, #Hp, #Hs⟩, #HΨ⟩
  iexists γt, Ψ; iframe Hp Hs HΨ

/-- **LT's lessor half** (in the lock predicate, over its history `hs`): the anchors `ans` at `q/2` (the apply thread
holds the other half, `ltOwn`), the pure tie, and each anchor's certificate. -/
def lessorLtMu (γl : GName) (q : Qp) (hs : List LSnap) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (ans : List LtAnc), lessorPinT γl γt ∗ monoListAuthOwn γt.an q.half ans ∗
    ⌜ltOk hs ans⌝ ∗ [∗list] x ∈ ans, ltCert γl x)

/-- **LT's apply-thread half**: the anchors' other half, with their order and their certificates (B9 option (a),
coordinator-E #84 7663340294, ledger Session 31: the lock's `ltOk` order and `[∗list] ltCert`, carried out of the lock
so that the apply thread's mark (`ltMark`) can extend its constancy past an anchor it made). -/
def ltOwn (γl : GName) (ans : List LtAnc) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ monoListAuthOwn γt.an (1 : Qp).half ans ∗
    ⌜ans.Pairwise (fun x y => x.1 < y.1 ∧ x.2.1 < y.2.1)⌝ ∗ [∗list] x ∈ ans, ltCert γl x)

/-- **A lower bound of the anchors** (persistent). -/
def ltAncLb (γl : GName) (ans : List LtAnc) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ monoListLbOwn γt.an ans)

instance ltAncLb_persistent (γl : GName) (ans : List LtAnc) : Persistent (ltAncLb (GF := GF) γl ans) := by
  unfold ltAncLb; infer_instance

omit package_sem in
instance ltAncLb_timeless (γl : GName) (ans : List LtAnc) : Timeless (ltAncLb (GF := GF) γl ans) := by
  unfold ltAncLb; infer_instance

/-- (#90 keepAliveOnce R (2), ledger Session 35) **A revoked lease's anchors** (persistent; `revokec`'s payload,
which `Revoke` proves before it closes the channel): a lower bound of the anchors ending in `y` and `x`, both
certified, with `id` in `y`'s domain and not in `x`'s (the revoke's own anchor); (ledger Session 38) `y`'s index
below `x`'s (the anchors' order, `ltOwn`'s), so that `y`'s committed prefix is a prefix of `x`'s. -/
def ltRevAnc (γl : GName) (id : w64) : IProp GF :=
  iprop(∃ (ans : List LtAnc) (y x : LtAnc), ltAncLb γl (ans ++ [y, x]) ∗ ltCert γl y ∗ ltCert γl x ∗
    ⌜id ∈ y.2.2 ∧ id ∉ x.2.2 ∧ y.2.1 < x.2.1⌝)

instance ltRevAnc_persistent (γl : GName) (id : w64) : Persistent (ltRevAnc (GF := GF) γl id) := by
  unfold ltRevAnc ltCert; infer_instance

/-- (LT step 3, keepers) **A snapshot with the last one's domain keeps the tie** (`hist_append_set`'s `Attach`/`Detach`,
and every append that keeps the map's domain): the new snapshot's last anchor is the old last snapshot's. -/
theorem ltOk_snoc_same {hs : List LSnap} {ans : List LtAnc} {τ σ : LSnap} (h : ltOk hs ans)
    (hlast : hs.getLast? = some τ) (hdom : ∀ id : w64, (σ.1.lookup id).isSome ↔ (τ.1.lookup id).isSome) :
    ltOk (hs ++ [σ]) ans := by
  obtain ⟨hne, hpw, hlt, htie⟩ := h
  refine ⟨hne, hpw, fun x hx => ?_, ?_⟩
  · have := hlt x hx; simp only [List.length_append, List.length_singleton]; omega
  intro j σ' hj x hx id
  rcases Nat.lt_or_ge j hs.length with hjl | hjl
  · rw [List.getElem?_append_left hjl] at hj
    exact htie j σ' hj x hx id
  · have hjeq : j = hs.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_append, List.length_singleton] at this; omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    have hτ : hs[hs.length - 1]? = some τ := by rw [List.getLast?_eq_getElem?] at hlast; exact hlast
    have hx' : ltLastAt ans (hs.length - 1) = some x := by
      unfold ltLastAt at hx ⊢
      rw [← hx]; congr 1
      apply List.filter_congr
      intro y hy; have := hlt y hy; simp only [decide_eq_decide]; omega
    rw [hdom]; exact htie _ τ hτ x hx' id

/-- (LT A1) **The first anchor's tie**: one snapshot `σ0` with domain `D0`, one anchor `(0, a0, D0)`. -/
theorem ltOk_init {σ0 : LSnap} {a0 : Nat} {D0 : List w64}
    (hdom : ∀ id : w64, (σ0.1.lookup id).isSome ↔ id ∈ D0) : ltOk [σ0] [(0, a0, D0)] := by
  refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, fun x hx => ?_, fun j σ hj x hx id => ?_⟩
  · rw [List.mem_singleton] at hx; subst hx; exact Nat.zero_lt_one
  · have hj0 : j = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp only [List.length_singleton] at this; omega
    subst hj0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    have hyes : decide (0 ≤ 0) = true := decide_eq_true (Nat.le_refl _)
    unfold ltLastAt at hx
    simp only [List.filter_cons, List.filter_nil, hyes, ↓reduceIte, List.getLast?_singleton,
      Option.some.injEq] at hx
    subst hx; exact hdom id

/-- (LT A1, the domain-changing appenders `Grant`/`Revoke`/`Recover`) **A new snapshot with a new anchor keeps the
tie**: the snapshot `σ` has domain `D`, the anchor `(|hs|, a, D)`, `a` above the last anchor's index. -/
theorem ltOk_snoc_new {hs : List LSnap} {ans : List LtAnc} {σ : LSnap} {a : Nat} {D : List w64}
    (h : ltOk hs ans) (ha : ∀ x, ans.getLast? = some x → x.2.1 < a)
    (hdom : ∀ id : w64, (σ.1.lookup id).isSome ↔ id ∈ D) :
    ltOk (hs ++ [σ]) (ans ++ [(hs.length, a, D)]) := by
  obtain ⟨hne, hpw, hlt, htie⟩ := h
  have hall : ∀ x ∈ ans, x.1 < hs.length ∧ x.2.1 < a := by
    intro x hx
    refine ⟨hlt x hx, ?_⟩
    have hal := ha (ans.getLast hne) (List.getLast?_eq_some_getLast hne)
    have heq : ans.dropLast ++ [ans.getLast hne] = ans := List.dropLast_concat_getLast hne
    generalize ans.getLast hne = l at hal heq
    rw [← heq] at hpw hx
    rcases List.mem_append.mp hx with hx | hx
    · have := (List.pairwise_append.mp hpw).2.2 x hx l (List.mem_singleton_self l)
      omega
    · rw [List.mem_singleton] at hx; subst hx; exact hal
  refine ⟨by simp, List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩,
    fun x hx => ?_, ?_⟩
  · rw [List.mem_singleton] at hy; subst hy; exact hall x hx
  · rcases List.mem_append.mp hx with hx | hx
    · have := hlt x hx; simp only [List.length_append, List.length_singleton]; omega
    · rw [List.mem_singleton] at hx; subst hx; dsimp only
      simp only [List.length_append, List.length_singleton]; omega
  intro j σ' hj x hx id
  rcases Nat.lt_or_ge j hs.length with hjl | hjl
  · rw [List.getElem?_append_left hjl] at hj
    have hnot : decide (hs.length ≤ j) = false := decide_eq_false (by omega)
    unfold ltLastAt at hx
    simp only [List.filter_append, List.filter_cons, List.filter_nil, hnot, Bool.false_eq_true, ↓reduceIte,
      List.append_nil] at hx
    exact htie j σ' hj x hx id
  · have hjeq : j = hs.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_append, List.length_singleton] at this; omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    have hyes : decide (hs.length ≤ hs.length) = true := decide_eq_true (Nat.le_refl _)
    unfold ltLastAt at hx
    simp only [List.filter_append, List.filter_cons, List.filter_nil, hyes, ↓reduceIte, List.getLast?_concat,
      Option.some.injEq] at hx
    subst hx; exact hdom id

/-- (LT A5–A7) **The last snapshot's domain is the last anchor's.** -/
theorem ltOk_last_dom {hs : List LSnap} {ans : List LtAnc} {τ : LSnap} {x : LtAnc} (h : ltOk hs ans)
    (hlast : hs.getLast? = some τ) (hx : ans.getLast? = some x) :
    ∀ id : w64, (τ.1.lookup id).isSome ↔ id ∈ x.2.2 := by
  obtain ⟨-, -, hlt, htie⟩ := h
  have hτ : hs[hs.length - 1]? = some τ := by rw [List.getLast?_eq_getElem?] at hlast; exact hlast
  have hx' : ltLastAt ans (hs.length - 1) = some x := by
    unfold ltLastAt
    rw [← hx]; congr 1
    rw [List.filter_eq_self]
    intro y hy; have := hlt y hy; simp only [decide_eq_true_eq]; omega
  exact htie _ τ hτ x hx'

/-- **An entry's anchor is a reading of this boot** (persistent), at the clock's semantics it was read at
(as `leaseAnchor`); (#90 r45, H1) with real time past the reading's (`realTimeLb a.2`), so that a later reading
`y` of the boot bounds the entry's `E` (`entry_reach_le`: `x.E ≤ max τ_a τ_y`, whichever came first). -/
def xAnchor (a : w64 × Nat) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (hX : HasExt clockExt) =>
      iprop(Clock.bootReading (GF := GF) a ∗ realTimeLb (G := hG.goose_globalGS) a.2)

instance xAnchor_persistent (a : w64 × Nat) : Persistent (xAnchor (GF := GF) a) := by
  unfold xAnchor
  refine BI.exists_persistent (h := fun S => ?_) _
  refine BI.exists_persistent (h := fun hok => ?_) _
  refine BI.exists_persistent (h := fun hX => ?_) _
  infer_instance

/-- **The epoch `ε` of the lessor `γl` started** at the reading `(ms, τs)`, with the handover bound `D`
(nanoseconds; persistent). (#90 r16, r13 (e) (3)) The start is a reading of this boot (`xAnchor`), so an entry's
anchor read later is within the drift bound of it (`Clock.readingDrift`), as `promote_entry_floor`'s `driftOk`
asks. -/
def epochStart (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ ε ↪[γt.es]□ (τs, ms, D) ∗
    ∃ a : w64 × Nat, xAnchor a ∗ ⌜(a.2 : Rat) = τs ∧ sint.Z a.1 = ms⌝)

instance epochStart_persistent (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) :
    Persistent (epochStart (GF := GF) γl ε τs ms D) := by
  unfold epochStart; infer_instance

/-- **This boot's clock has passed `m`** (persistent): a bound `v ≥ m` of it. (#90 r44) At the program's semantics of
the clock, whichever it is (`S`, with `ClockSemOk` and the `HasExt` that pins it, as `xS3`): until r44 the `HasExt`
was at the instance in scope here, `clock_semantics`, so a proof at a generic semantics (every lessor proof) could
not make one (`Expired`'s seal mint, the first maker, found it). -/
def xClockPast (m : Int) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (hX : @HasExt _ _ _ clockExt S _) => BIBase.exists fun (v : w64) =>
      iprop(machineClockLb v ∗ ⌜m ≤ sint.Z v⌝)

instance xClockPast_persistent (m : Int) : Persistent (xClockPast (GF := GF) m) := by
  unfold xClockPast
  refine BI.exists_persistent (h := fun S => ?_) _
  refine BI.exists_persistent (h := fun hok => ?_) _
  refine BI.exists_persistent (h := fun hX => ?_) _
  infer_instance

/-- **S3, the clock's step restriction, as one proposition** (lease timing stage B, r7; coordinator-E #84
7532176176 Q1): every reading of the program's clock satisfies `Clock.ReadingCond` (`ClockStepSat`), stated
without the clock's instances in scope, for every semantics of the clock the program has (`HasExt` pins it,
`HasExt.sem_eq`: at the instances in scope it is `ClockStepSat ReadingCond`, `xS3_iff`). The one hypothesis
`Remaining`'s and `expired`'s posts (`remainingOf`, `remainingAt`) and the expiry tie are conditional on. -/
def xS3 : Prop :=
  ∀ (S : ExtSemantics clockExt) [ClockSemOk] [HasExt clockExt], ClockStepSat Clock.ReadingCond

/-- **An entry's payload**: a grant entry of epoch `ε` carries `Wg γl id ε τ0` at a bound `τ0` of its reading's real
time (#90 pg89, ledger pg85 G1) and (#90 pg91, ledger pg90 U1) under S3 its deadline `Grant`'s `hnw` (its reading's
monotonic value plus its TTL at most `m`), and (#90 pg95, ledger pg93 (c′)) a snapshot of the reader history where `id`
is live (the grant's, made before the entry), a promote entry `Wp γl id ε` and (#90 pg104, ledger pg103 T-pg103a) the same
witness (`Promote`'s last snapshot, whose map has `id`). (#90 Session 62, `extend ≥ 0`) Under S3 every entry's deadline
is past a reading `b` of the boot by its TTL (`xPayload_ext`): a first-loop promote entry's its anchor (`extend` is
not negative), a piled one's the first loop's (the pile-up `delay` may be negative, but the piled deadline is at least
the first one, `promoteLoop_piled_ge_first`), a renew entry's the refresh's (`keepAnchor` may keep an older anchor). -/
def xPayload (γl : GName) (id : w64) (x : XEntry) : IProp GF :=
  match x.kind with
  | .grant => iprop((∃ τ0 : Rat, ⌜τ0 ≤ (x.a.2 : Rat) ∧ (xS3 → sint.Z x.a.1 + x.t * 1000000000 ≤ x.m)⌝ ∗
      lessorWg γl id x.ep τ0) ∗ ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝)
  | .promote => iprop(lessorWp γl id x.ep ∗ (∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) ∗
      ∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝)
  | .renew => iprop(∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝)

instance xPayload_persistent (γl : GName) (id : w64) (x : XEntry) :
    Persistent (xPayload (GF := GF) γl id x) := by
  unfold xPayload; split <;> infer_instance

/-- (#90 r22, ruling (A) of 7541024087) **(mono) at the started epochs**: within a segment of an epoch whose start
`Es` records, the entries only grow (`epochMono`'s, per epoch). An epoch with no recorded start (an out-of-class
promotion, decided at `Promote`'s end) asks nothing: its floor is vacuous too, and no client guarantee reads it. -/
def epochMonoS (Es : GMap Nat (Rat × Int × Int)) (h : List XEntry) : Prop :=
  ∀ (ε : Nat) (S : Rat × Int × Int), Es.lookup ε = some S → (segIn h ε).Pairwise (fun x y => x.E ≤ y.E)

/-- (#90 r29) **A `.promote` entry's epoch started at a reading of this boot**, once `Es` records its start: the
start's values are a reading's (`xAnchor`). `Promote` appends its `.promote` entries before it records the start
(with its first reading in hand); over an empty map it appends none, so the start it records with no reading has no
`.promote` entry to anchor. -/
def xStartA (Es : GMap Nat (Rat × Int × Int)) (x : XEntry) : IProp GF :=
  iprop(⌜x.kind ≠ .promote ∨ Es.lookup x.ep = none⌝ ∨
    ∃ (τs : Rat) (ms D : Int) (a : w64 × Nat),
      ⌜Es.lookup x.ep = some (τs, ms, D) ∧ (a.2 : Rat) = τs ∧ sint.Z a.1 = ms⌝ ∗ xAnchor a)

instance xStartA_persistent (Es : GMap Nat (Rat × Int × Int)) (x : XEntry) :
    Persistent (xStartA (GF := GF) Es x) := by
  unfold xStartA; infer_instance

/-- **A lease's history's facts** (pure: (mono) and L1 at every started epoch, `epochMonoS`, `epochFloor`; (#90 r29)
no epoch starts with a `.renew`, `epochFirstOk`; (#90 pg95, ledger pg93 (c′)) at most one `.grant`; (#90 pg104, ledger
pg102 T-pg102b) no `.grant` in an epoch begun with a `.promote`, `promoNoGrant`; per entry: its bound its anchor's, the anchor a reading of this boot,
the payload; (#90 r29) a `.promote` entry's recorded start anchored, `xStartA`). -/
def xhistOk (γl : GName) (id : w64) (h : List XEntry) (Es : GMap Nat (Rat × Int × Int)) : IProp GF :=
  iprop(⌜epochMonoS Es h ∧ (∀ (ε : Nat) (τs : Rat) (ms D : Int), Es.lookup ε = some (τs, ms, D) →
      epochFloor h ε τs D) ∧ epochFirstOk h ∧ h.countP (fun x => x.kind = .grant) ≤ 1 ∧ promoNoGrant h⌝ ∗
    ([∗list] x ∈ h, ⌜entryOk x⌝ ∗ xAnchor x.a ∗ xPayload γl id x ∗ ttlRec γl id x.t) ∗
    [∗list] x ∈ h, xStartA Es x)

/-- The namespace of the lessor's time invariant. -/
def lessorTimeN : Namespace := nroot .@ "lessor_time"

/-- **The lessor's time invariant** (`notes/lease-stage-b.md` §1.2) at the time names `γt` of the lessor `γl`:
half the authority of the histories' names `H` and half of each history (the other halves `le.mu`'s,
`lessorTimeMu`; milestone 2e), the authorities of the seals `Sl`, of the
epochs' ends `Ee` and starts `Es`; each history's facts (`xhistOk`); each seal the last entry of its epoch in its
lease's (current) history, which the clock has passed (milestone 2e: stated in the history's own clause, so that
an append to a sealed epoch must refute the seal; until then over a lower bound of the history, which did not);
per segment of the epoch (`sealOk`, keyed by `segIdx`; ruling 2 of #90 7522595641), so that a grant, which starts a
new segment, needs refute none. (Milestone 2a) A seal also records what minting it took and what
`Renew`'s re-check refutes it with: the lessor's no-expiry bit `γt.nx` is false (an `Expired` reading found the lease
past, which `nx = true` excludes: `Expired`'s premise `nx = true → leasesNoExpiry`; nx, D1, until 2026-12-11 the
premise `¬ leasesNoExpiry` itself), and its entry's monotonic value below `2^62` (a
no-mono entry, `m ≥ 2^62`, is never sealed). (2026-12-08, the seal freeze) And half of the freeze `f` (`fz`; the
other half is `le.mu`'s, at `none` in every reader's share): the frozen lease's current segment has no seal (`fzOk`),
so that no seal of it is minted while the write lock holds the freeze (`Renew`, from its re-check to its append; a
minter, holding a reader's share, refutes the freeze). (#90 r11 item 1) The starts' authority `Es` is halved with
`le.mu` (`epochEsMu`), which bounds its epochs by the current one, so that `Promote` can record its new epoch's start
(`lessorTimeMu_start`). (#90 r23) The primacy elements' authority `Ee` is halved with `le.mu` likewise
(`epochEeMu`, inside `epochEsMu`), which bounds its keys by the current epoch, so that `Promote` can mint its new
epoch's element (`lessorTimeMuT_bump`). (#90 r26) A seal of a `.promote` entry is of an epoch whose start is
recorded (`Es`): `Promote` records its epoch's start only at its end, under the write lock, so its second
`.promote` append to a lease (the piled refresh, `lessorTimeMuQ_repromote`) refutes a seal of the first. (#90 r28) Each seal's persistent element `k ↪[γt.sl]□ x`
is kept beside it, so that a reader finding its segment already sealed returns that seal (`Expired`'s post). (#90 pg86,
W4, ledger pg86) Every recorded start carries the creator's start pin's fact (`lessorWs`), last. -/
def lessorTimeInv (γl : GName) (γt : LessorTimeNames) : IProp GF :=
  iprop(∃ (H : GMap w64 GName) (Sl : GMap (w64 × Nat × Nat) XEntry) (Ee : GMap Nat Unit)
      (Es : GMap Nat (Rat × Int × Int)) (f : Option w64),
    ghostMapAuth γt.xh (1 : Qp).half H ∗ ghostMapAuth γt.sl 1 Sl ∗ ghostMapAuth γt.ee (1 : Qp).half Ee ∗
    ghostMapAuth γt.es (1 : Qp).half Es ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) f ∗
    ([∗map] id ↦ γh ∈ H, ∃ h : List XEntry, monoListAuthOwn γh (1 : Qp).half h ∗ xhistOk γl id h Es ∗
      ⌜sealOk (fun ε n => Sl.lookup (id, ε, n)) h ∧ fzOk f id h (fun ε n => Sl.lookup (id, ε, n))⌝) ∗
    ⌜∀ (k : w64 × Nat × Nat) (x : XEntry), Sl.lookup k = some x →
      (H.lookup k.1).isSome ∧ (x.kind = .promote → (Es.lookup k.2.1).isSome)⌝ ∗
    ([∗map] k ↦ x ∈ Sl, k ↪[γt.sl]□ x ∗ xClockPast x.m ∗ ⌜γt.nx = false ∧ x.m < 2 ^ 62⌝) ∗
    ([∗map] ε ↦ _S ∈ Es, lessorWs γl ε))

/-- The words of an expiry the time ghost records (`xe`): its wall and monotonic words, what `IsZero`, `hasMono`
and `ext'` read (milestone 2d). -/
def xv (e : _root_.Perennial.time.Time) : w64 × w64 := (e.wall', e.ext')

/-- **A share `q` of the lease `id`'s recorded expiry** `v` (milestone 2d): the element of the lessor `γl`'s expiry
map `xe`, held in the lease's `leaseMeta` beside the field it records; the authority is `le.mu`'s
(`lessorTimeMu`). -/
def xexpFrag (γl : GName) (id : w64) (q : Qp) (v : w64 × w64) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ id ↪[γt.xe]{#q} v)

/-- **`le.mu`'s share `q` of an expiry history** `γh` (milestone 2e): the share `q/2` of its authority (the
time invariant holds the other half, so an append needs the write lock and the invariant), at a history with
the property `φ` (the expiry tie's, per lease); with the history's name's element `id ↪[γx]□ γh` of the names'
map `γx`. -/
def xhistMu (γx : GName) (φ : List XEntry → Prop) (id : w64) (γh : GName) (q : Qp) : IProp GF :=
  iprop(id ↪[γx]□ γh ∗ ∃ h : List XEntry, monoListAuthOwn γh q.half h ∗ ⌜φ h⌝)

/-- (Lease stage B step 4, #90 r11 item 2) **The epoch bound of a history**: every entry of `h` is of an epoch below
`b` (`ε + 1` for the current epoch `ε`, `le.mu`'s; `ε` between `Promote`'s bump and its start's record, when the new
epoch `ε` has no entry yet). -/
def epochBelow (b : Nat) (h : List XEntry) : Prop := ∀ x ∈ h, x.ep < b

/-- (#90 r23) **`le.mu`'s share `q` of the epochs' primacy elements**: the share `q/2` of their authority (the time
invariant holds the other half), at elements `Ee` all of an epoch below `b` (`ε + 1` for the current epoch `ε`): no
one minted an element of a later epoch, so `Promote`'s bump can mint its new epoch's (`lessorTimeMuT_bump`). -/
def epochEeMu (γt : LessorTimeNames) (q : Qp) (b : Nat) : IProp GF :=
  iprop(∃ Ee : GMap Nat Unit, ghostMapAuth γt.ee q.half Ee ∗ ⌜∀ (k : Nat) (u : Unit), Ee.lookup k = some u → k < b⌝)

/-- (#90 r11 item 1) **`le.mu`'s share `q` of the epochs' starts**: the share `q/2` of their authority (the time
invariant holds the other half), at starts `Es` all of an epoch below `b` (`ε + 1`; `ε` while `Promote`'s new epoch
`ε` has no start yet, `lessorTimeMuFresh`). -/
def epochEsMu (γt : LessorTimeNames) (q : Qp) (b : Nat) : IProp GF :=
  iprop(∃ Es : GMap Nat (Rat × Int × Int), ghostMapAuth γt.es q.half Es ∗
    ⌜∀ (k : Nat) (S : Rat × Int × Int), Es.lookup k = some S → k < b⌝ ∗ epochEeMu γt q b)

/-- **`le.mu`'s share `q` of the lessor's time ghost** (lease timing stage B), at the lease map `M` and
`demotec`'s value `dc`: the share `q/2` of the epoch (the apply thread holds the other half, `epochHalf`);
(milestone 2d) the share `q` of the expiry map's authority, at a map `X` of the live ids (those of `M`), whose
elements the leases' `leaseMeta`s hold: what the expiry tie (milestone 2's next step) reads each live lease's
expiry through; (milestone 2e) the share `q/2` of the histories' names' authority `H` and of every history
(`xhistMu`; the time invariant holds the other halves): every history the lessor ever made, a revoked
lease's too (an id `Recover` brings back keeps its history). (#90 r11) Every history's entries of an epoch `≤ ε`
(`epochBelow`), and the share `q/2` of the epochs' starts, all of an epoch `≤ ε` (`epochEsMu`): what `Promote`'s bump
turns into `lessorTimeMuFresh` (no entry, no start of the new epoch), for its start's record. -/
def lessorTimeMu (γl : GName) (M : GMap w64 Loc) (_dc : GoChan) (q : Qp) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (ε : Nat) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep q.half ε ∗ ghostMapAuth γt.xe q X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh q.half H ∗ ([∗map] id ↦ γh ∈ H, xhistMu γt.xh (epochBelow (ε + 1)) id γh q) ∗
    epochEsMu γt q (ε + 1))

/-- (#90 r11 item 1) **`le.mu`'s whole time share, the epoch `ε` fresh**: as `lessorTimeMu … 1` at the epoch `ε`, with
no history entry and no start of `ε` (`epochBelow ε`, `epochEsMu … ε`). `Promote`'s bump makes it
(`lessorTimeMu_bump`); its start's record at its first reading (`lessorTimeMu_start`), or its end with no lease
(`lessorTimeMuFresh_weak`), leaves it. -/
def lessorTimeMuFresh (γl : GName) (M : GMap w64 Loc) (ε : Nat) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep (1 : Qp).half ε ∗ ghostMapAuth γt.xe 1 X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh (1 : Qp).half H ∗ ([∗map] id ↦ γh ∈ H, xhistMu γt.xh (epochBelow ε) id γh 1) ∗
    epochEsMu γt 1 ε)

/-- **The lessor `γl`'s reader-side invariant** (persistent); (lease-timing, 2026-12-08) and its reader
pool's invariant (`lessorPoolBody`, its copies' predicate left open: `lessorRdOf` is defined from the
lessor's lock's, which names this), whose level-0 tokens a lease's expiry pool counts with its own
(`leaseExp_borrow`).

The pool's invariant is here at some `R` (`∃ R`), while `lessorRdPool`'s and `lessorPoolAuth`'s is at
`lessorRdOf γl`. Harmless: both bodies hold the pool's whole counter `ownTokAuth (lrnPool γr) b` (full fraction,
exclusive), allocated once by `NewLessor`, so at most one invariant at `lessorPoolN` with that name can be
allocated and the two are the same; and the proofs that open it through `lessorRdInv` (`leaseExp_borrow`) only
count its loans and level-0 tokens, never take or give an `R`. (Lease timing stage B, 2026-12-08) And the
lessor's time invariant (`lessorTimeInv`). -/
def lessorRdInv (γl : GName) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ inv lessorRdN (lessorRdBody γl γr) ∗
    (∃ R : IProp GF, inv lessorPoolN (lessorPoolBody (lrnPool γr) (lrnStock γr) R)) ∗
    inv lessorTimeN (lessorTimeInv γl (lrnTime γr)))

instance lessorRdInv_persistent (γl : GName) : Persistent (lessorRdInv (GF := GF) γl) := by
  unfold lessorRdInv; infer_instance

end defs

/-! ### The expiry tie's definitions (moved from `LessorTimeTie.lean` and `LeaseRealTime.lean` with the swap,
#90 r31: `lessorExtra` names `lessorTimeMuT`) -/

section tieDefs
variable [GooseExts] [GooseSemantics] [GooseInterp]

/-- **The expiry words `v` carry a monotonic reading**: the wall word's `hasMonotonic` flag (`Time.hasMono`). -/
def xvMono (v : w64 × w64) : Prop := v.1 &&& W64 9223372036854775808 ≠ W64 0

instance (v : w64 × w64) : Decidable (xvMono v) := by unfold xvMono; infer_instance

/-- The words of the zero time, `forever` (`IsZero`). -/
def xvForever : w64 × w64 := xv (zero_val _root_.Perennial.time.Time)

/-- **The expiry tie at one live lease** (`notes/lease-stage-b.md` §1.2 [M3.3]): its expiry words `v` are
`forever`; or they have no monotonic reading and the history `h`'s last entry is unreachable (`m ≥ 2^62`); or they
have one, the lessor is primary (`pr`), and `h`'s last entry is of the current epoch `ε`, at the monotonic value
`ext' + s` (`s` the `startNano`), with the lease's TTL `t`. (#90 r19, ruling Q1 of #84 7532176176) Under S3
(`xS3`, the hypothesis `Remaining.spec` takes): without it the tie is vacuous, and a writer that cannot keep it
splits on `xS3` classically (`lessorTimeMuT_update_noS3`). (#90 r24, note r23 (4) (a)) In the second arm, while
primary the last entry is of the current epoch too (it was written by a primary `Grant`, `Promote` or `Renew` of `ε`):
what `Renew`'s append in the freeze mode asks of a record without a monotonic reading. -/
def xTie (s : Int) (ε : Nat) (pr : Prop) (t : Int) (v : w64 × w64) (h : List XEntry) : Prop :=
  xS3 → v = xvForever ∨
  (¬ xvMono v ∧ ∃ x, h.getLast? = some x ∧ 2 ^ 62 ≤ x.m ∧ (pr → x.ep = ε)) ∨
  (xvMono v ∧ pr ∧ ∃ x, h.getLast? = some x ∧ x.ep = ε ∧ x.m = sint.Z v.2 + s ∧ x.t = t)

/-- **The tie at a lease's record** `ov` (the expiry map's lookup: none for a lease not live); (#90 r11 item 2) and
the history's epoch bound, its entries all of an epoch `≤ ε` (`epochBelow`), live or not. -/
def xTieAt (s : Int) (ε : Nat) (pr : Prop) (t : Int) (ov : Option (w64 × w64)) (h : List XEntry) : Prop :=
  (∀ v, ov = some v → xTie s ε pr t v h) ∧ epochBelow (ε + 1) h

/-- (#90 r24 item 2 (b)) **A record's wall is past Go's window**: its seconds since year 1 (the `ext` word of a time
without a monotonic reading) at least `wallToInternal + 2^33` (Unix seconds `≥ 5907646592`, after 2157): what
`addSec`'s strip leaves (`Lease.refresh.spec`'s r23 post, when the monotonic sum did not overflow). No time with a
monotonic reading is `After` it (`after_wall_false`), so `Renew` never replaces it. (#90 r52) And its nanoseconds
(`wall`'s low 30 bits, `Time.nsecOf`) below a second: with the seconds, what `xWallT` (`time.Until`'s wall branch)
asks of it. -/
def xWall (v : w64 × w64) : Prop :=
  59453308800 + 2 ^ 33 ≤ sint.Z v.2 ∧ sint.Z (W32 (uint.Z (v.1 &&& W64 1073741823)) : w32) < 1000000000

/-- (#90 r24 item 2 (b)) **Under S3, every record of the leases `Z` without a monotonic reading has its wall past Go's
window** (`forever` aside). What `le.mu` keeps of a started epoch (`epochEsMuW`), and `Promote`'s appends of the
leases done, under the class. -/
def xWallOn (Z : w64 → Prop) (X : GMap w64 (w64 × w64)) : Prop :=
  xS3 → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → Z id → v ≠ xvForever → ¬ xvMono v → xWall v

/-- `xWallOn` for every lease. -/
abbrev xWallOk (X : GMap w64 (w64 × w64)) : Prop := xWallOn (fun _ => True) X

/-- (#90 lease-timing, D1a P3a2a, ruling (a); P3a2e) **Under S3, the cap bit and primacy, every record of a lease
outside `Z` that is not `forever` has a monotonic reading, or its wall past Go's window** (`xWall`): the clause that
narrows `xTie`'s second arm to a wall past 2157 (gap G1, `xTie_capped`). Go's `Time.Add` strips the reading in
`addSec` exactly when the wall leaves the window (the int64 overflow of the sum is excluded at every writer), which
`Promote`'s piled refresh can reach (a long loop, many leases: `d1p3a2d`). Its writers: `Grant` (always in class),
`Renew` (at 0, with a capped TTL), `Promote` (the first loop in class, the piled one by the refresh's strip post), the
others writing `forever` or removing. -/
def xMonoCap (cap : Bool) (pr : Prop) (Z : w64 → Prop) (X : GMap w64 (w64 × w64)) : Prop :=
  xS3 → cap = true → pr → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → ¬ Z id → v ≠ xvForever →
    xvMono v ∨ xWall v

/-- (#90 lease-timing, D1a P3a2a; P3a2e) **A capped record's tie is the monotonic arm, or its wall is past Go's
window**: with S3, a record not `forever` with a monotonic reading or a wall past 2157 (`xMonoCap`'s), `xTie` gives
the last entry of the current epoch at `ext + s` with the TTL (and primacy), or the record has no reading and its wall
is past the window (what `time.Until`'s wall branch reads: positive against a reading before 2125). -/
theorem xTie_capped (s : Int) (ε : Nat) (pr : Prop) (t : Int) (v : w64 × w64) (h : List XEntry) (hS : xS3)
    (hv : v ≠ xvForever) (hm : xvMono v ∨ xWall v) (ht : xTie s ε pr t v h) :
    (pr ∧ ∃ x, h.getLast? = some x ∧ x.ep = ε ∧ x.m = sint.Z v.2 + s ∧ x.t = t) ∨ (¬ xvMono v ∧ xWall v) := by
  rcases ht hS with h1 | ⟨hnm, -⟩ | ⟨-, hpr, hx⟩
  · exact absurd h1 hv
  · exact Or.inr ⟨hnm, hm.resolve_left hnm⟩
  · exact Or.inl ⟨hpr, hx⟩

end tieDefs

section tieIris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 pg45, S8a; pg37 ruling 3) **The time `t` is a reading of this boot at real time `τ`** (persistent;
instance-free, as `xAnchor`): `time.Now`'s result for a reading `mono` at real time `n = τ`, with `startNano` `s`:
its monotonic field, when it has one, is `mono − s`; in S3 (`xS3`) it has one and `mono` is in `(0, 2^62)`. -/
def xAnchorAt (t : _root_.Perennial.time.Time) (τ : Rat) : IProp GF :=
  iprop(∃ (mono s : w64) (n : Nat), ⌜τ = (n : Rat)⌝ ∗ xAnchor (mono, n) ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗
    ⌜(t.hasMono = true → t.ext' = mono - s) ∧
      (xS3 → t.hasMono = true ∧ 0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62)⌝)

instance xAnchorAt_persistent (t : _root_.Perennial.time.Time) (τ : Rat) :
    Persistent (xAnchorAt (GF := GF) t τ) := by
  unfold xAnchorAt; infer_instance

/-- **The primacy tie** (`notes/lease-stage-b.md` §1.2 [M3.1]): while the lessor is primary (`demotec ≠ nil`)
`le.mu` owns the epoch `ε`'s primacy element (its share `q`), so `epochEnded γl ε` is refuted under the write lock;
once it is not, `ε` has ended. -/
def primTie (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) (q : Qp) : IProp GF :=
  if dc = chan.nil then iprop(ε ↪[γt.ee]□ ()) else iprop(ε ↪[γt.ee]{#q} ())

/-- One live lease's TTL in `T`: its `l.ttl` (persistent). -/
def xTtlAt (T : GMap w64 Int) (id : w64) (l : Loc) : IProp GF :=
  iprop(∃ tw : w64, lsF go!"ttl" l ↦□ tw ∗ ⌜T.lookup id = some (sint.Z tw)⌝)

/-- **The leases' TTLs** `T`: each live lease's is its `l.ttl` (`leaseMeta`'s, persistent), what the tie's entries'
`t` is (`Renew`'s floor: the renewed entry has the TTL of the entry before it). -/
def xTtlTie (M : GMap w64 Loc) (T : GMap w64 Int) : IProp GF :=
  iprop([∗map] id ↦ l ∈ M, xTtlAt (GF := GF) T id l)

instance xTtlTie_persistent (M : GMap w64 Loc) (T : GMap w64 Int) : Persistent (xTtlTie (GF := GF) M T) := by
  unfold xTtlTie xTtlAt; infer_instance

/-- (#90 r28, gap (b) option (ii)) **If `R`, the epoch `ε` has a recorded start** (persistent): its start's element
`ε ↪[γt.es]□ S`. In `lessorTimeMuX` at `R := xS3 ∧ γt.nx = false ∧ dc ≠ nil` (nx, D1: until 2026-12-11 `¬ leasesNoExpiry`): under S3, while primary (leases expiring; #90 r39), the current epoch is
started (`Promote` records its start under S3 always, proving its class itself), which `Expired`'s seal of a
`.promote` entry asks (`lessorTimeInv`'s r26 conjunct). -/
def epochStartedIf (γt : LessorTimeNames) (ε : Nat) (R : Prop) : IProp GF :=
  iprop(⌜¬ R⌝ ∨ ∃ S : Rat × Int × Int, ε ↪[γt.es]□ S)

instance epochStartedIf_persistent (γt : LessorTimeNames) (ε : Nat) (R : Prop) :
    Persistent (epochStartedIf (GF := GF) γt ε R) := by
  unfold epochStartedIf; infer_instance

/-- (#90 r34, the coordinator's decision of r33) **Under S3, while primary, every live lease's TTL is in fix12's cap**
`[0, 946080000]` (`MaxLeaseTTL`), over the tie's TTL map `T`: what `Renew`'s append reads (`lessorTimeMuT_ttl`).
`Grant` keeps it (its cap check, `lessorMtTie`), `Promote` establishes it (`xClass`'s per-lease part). -/
def xTtlCap (dc : GoChan) (M : GMap w64 Loc) (T : GMap w64 Int) : Prop :=
  xS3 → dc ≠ chan.nil → ∀ (id : w64) (t : Int), (M.lookup id).isSome → T.lookup id = some t →
    0 ≤ t ∧ t ≤ 946080000

/-- (#90 r24 item 2 (b)) **`le.mu`'s share `q` of the epochs' starts, at the current epoch `ε`, with `P` if `ε` has a
recorded start**: `epochEsMu γt q (ε + 1)` whose starts `Es` are named, so that a fact of `le.mu`'s (`P`: in
`lessorTimeMuX`, `xWallOk` of its records) can be conditional on `ε`'s start. (#90 r28) With `epochStartedIf … R`: the
start is recorded if `R`. (#90 r53) And `P` unconditionally while the lessor's no-expiry bit `γt.nx` is false (nx, D1: until 2026-12-11 the deployment
premise `leasesNoExpiry` false):
in `lessorTimeMuX`, `xWallOk` of the records of a lessor that is not primary, or whose epoch has no recorded start
(`Promote`'s end gives it from its class, which it proves under S3 with leases expiring; a non-primary lessor writes
only `forever`), what `Expired`'s reading of a record without a monotonic reading asks. -/
def epochEsMuW (γt : LessorTimeNames) (q : Qp) (ε : Nat) (P R : Prop) : IProp GF :=
  iprop(∃ Es : GMap Nat (Rat × Int × Int), ghostMapAuth γt.es q.half Es ∗
    ⌜∀ (k : Nat) (S : Rat × Int × Int), Es.lookup k = some S → k < ε + 1⌝ ∗
    ⌜(∀ S : Rat × Int × Int, Es.lookup ε = some S → P) ∧ (γt.nx = false → P)⌝ ∗ epochEeMu γt q (ε + 1) ∗
    epochStartedIf γt ε R)

/-- **`le.mu`'s share `q` of the lessor's time ghost, with the ties, the leases `Z` exempt from the primacy
conjunct** (#90 r20; `notes/lease-stage-b.md` §1.2): as `lessorTimeMu`, and every history's property is the expiry
tie at the lease's record (`xTieAt`, at `startNano` `s`, the epoch `ε`, the primacy `dc ≠ nil` and the lease's TTL in
`T`), every live lease whose expiry is not `forever` has a history, **under S3, while primary, no live lease outside
`Z` has the expiry `forever`** (what `Renew` reads: a `forever` record it would replace has no entry of the epoch),
the live leases' TTLs (`xTtlTie`), and the primacy tie. `Z` is the loose share's (`Demote`'s loop, which writes
`forever` lease by lease before it leaves the primary state, and `Promote`'s, which enters it with every record
`forever` and refreshes them one by one); `lessorTimeMuT` is `Z` empty. (#90 r24 item 2 (b)) **If the current epoch
has a recorded start, every record without a monotonic reading has its wall past Go's window** under S3
(`epochEsMuW … (xWallOk X)`): `Promote`'s end records the start only under its class, which gives it
(`lessorTimeMuP_finish`); `Grant` and `Renew` keep it for TTLs in fix12's cap; `Renew` reads it (its `hv`). (#90 r28)
**Under S3, while primary, the current epoch is started** (`epochStartedIf`, inside `epochEsMuW`): `Promote`
proves its class under S3 itself (`lessorTimeMuP_finish`'s `xS3 → C`); `Expired`'s seal mint reads it. -/
def lessorTimeMuX (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) (Z : w64 → Prop) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (ε : Nat) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName) (s : w64)
      (T : GMap w64 Int),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep q.half ε ∗ ghostMapAuth γt.xe q X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh q.half H ∗
    ([∗map] id ↦ γh ∈ H, xhistMu γt.xh
      (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id)) id γh q) ∗
    ⌜∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever → (H.lookup id).isSome⌝ ∗
    ⌜(xS3 → dc ≠ chan.nil → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → ¬ Z id → v ≠ xvForever) ∧
      xTtlCap dc M T ∧ xMonoCap γt.cap (dc ≠ chan.nil) Z X⌝ ∗
    xTtlTie M T ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ primTie γt ε dc q ∗
    dghostVar γt.fz (DFrac.own q.half) (none : Option w64) ∗
      epochEsMuW γt q ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil))

/-- **`le.mu`'s share `q` of the lessor's time ghost, with the ties** (`lessorTimeMuX`, no lease exempt). To replace
`lessorTimeMu` in `lessorMu` once every writer keeps it (`notes/STATUS.md`). -/
def lessorTimeMuT (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) : IProp GF :=
  lessorTimeMuX γl M dc q (fun _ => False)

end tieIris



section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]


/-- **The owner's witness at the window `w`** (auth-lease S4 item 7b F1, 2026-11-17): in a window `(s, T)`, an index
`j ≥ s` of the history whose snapshot has the item map `I` (`True` with no window). The owner gives it (`win_wit`) at
a store transaction's commit, with `I` its items after: the store's caller records that the lessor had reached them. -/
def winWit (γl : GName) (w : Option LWin) (I : GMap LeaseItem w64) : IProp GF :=
  match w with
  | none => iprop(True)
  | some (s, _) => iprop(∃ (j : Nat) (σ : LSnap), lessorAt γl j σ ∗ ⌜s ≤ j ∧ σ.2.1 = I⌝)

instance winWit_persistent (γl : GName) (w : Option LWin) (I : GMap LeaseItem w64) :
    Persistent (winWit (GF := GF) γl w I) := by
  unfold winWit; split <;> infer_instance

theorem winWit_none (γl : GName) (I : GMap LeaseItem w64) : winWit (GF := GF) γl none I = iprop(True) := rfl

/-- **The ids the lessor `γl` ever had are among `U`** (the lease-expiry plan's E3 (c),
2026-11-05; exclusive): the owner's half of the ghost variable whose other half `lessorRdBody`
holds, with every id of the history in `U` (`histIn`). `NewLessor` gives it at `[]`; `Grant` adds
its id, `Recover` its records' ids; `Revoke`, `Attach` and `Detach` leave it. -/
def leaseEver (γl : GName) (U : List w64) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ dghostVar γr.2.2.2.1 (DFrac.own (1 : Qp).half) U)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The lease `id` was requested at the TTL `r`** (the lease-expiry plan's S2–S4, Q-S8,
2026-11-05; persistent): the discarded element of the lessor's requested TTLs' map, which
`Grant` issues for its new lease (the TTL its caller asked for) and `Recover` for each recovered
lease (the TTL its caller names for the record). Every TTL the history gives `id` is at least `r`
(`leaseTTLAt_ge_req`). -/
def leaseReqIs (γl : GName) (id r : w64) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ ghostMapElem γr.2.2.2.2.1 id DFrac.discard r)

instance leaseReqIs_persistent (γl : GName) (id r : w64) :
    Persistent (leaseReqIs (GF := GF) γl id r) := by
  unfold leaseReqIs; infer_instance

/-- **A lower bound `m` of the lessor's history** (persistent): a prefix of it, with an index `m`.
What a reader holds of the history it has observed (`lessorLb_get`); smaller bounds follow
(`lessorLb_le`). -/
def lessorLb (γl : GName) (m : Nat) : IProp GF :=
  iprop(∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗ monoListLbOwn γr.1 hs ∗
    ⌜m < hs.length⌝)

instance lessorLb_persistent (γl : GName) (m : Nat) : Persistent (lessorLb (GF := GF) γl m) := by
  unfold lessorLb; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]


/-- **A snapshot of the history is a lower bound of it** (the lease-expiry plan's E2 revision 5,
C3): its index. -/
theorem lessorAt_lb (γl : GName) (i : Nat) (σ : LSnap) :
    lessorAt (GF := GF) γl i σ ⊢ lessorLb γl i := by
  unfold lessorAt lessorLb monoListIdxOwn
  iintro ⟨%γr, #Hp, %hs, %Hhs, #Hlb⟩
  iexists γr, hs; iframe Hp Hlb; ipureintro
  exact (List.getElem?_eq_some_iff.1 Hhs).1

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`l` is the lease of `id` at an index no earlier than `m`** (persistent). -/
def leaseLiveFrom (γl : GName) (m : Nat) (id : w64) (l : Loc) : IProp GF :=
  iprop(∃ (i : Nat) (σ : LSnap), ⌜m ≤ i ∧ σ.1.lookup id = some l⌝ ∗ lessorAt γl i σ)

instance leaseLiveFrom_persistent (γl : GName) (m : Nat) (id : w64) (l : Loc) :
    Persistent (leaseLiveFrom (GF := GF) γl m id l) := by
  unfold leaseLiveFrom; infer_instance

/-- **The lessor's TTL of `id` at the index `i` is `t`** (the lease-expiry plan's R5, 2026-11-04;
persistent): the snapshot there records `t` for `id` (the `ttl` field of its lease there:
`ttlTie`). -/
def leaseTTLAt (γl : GName) (i : Nat) (id : w64) (t : w64) : IProp GF :=
  iprop(∃ σ : LSnap, ⌜σ.2.2.lookup id = some t⌝ ∗ lessorAt γl i σ)

instance leaseTTLAt_persistent (γl : GName) (i : Nat) (id t : w64) :
    Persistent (leaseTTLAt (GF := GF) γl i id t) := by
  unfold leaseTTLAt; infer_instance

/-- **No lease of `id` at an index no earlier than `m`** (persistent). -/
def leaseAbsentFrom (γl : GName) (m : Nat) (id : w64) : IProp GF :=
  iprop(∃ (i : Nat) (σ : LSnap), ⌜m ≤ i ∧ σ.1.lookup id = none⌝ ∗ lessorAt γl i σ)

instance leaseAbsentFrom_persistent (γl : GName) (m : Nat) (id : w64) :
    Persistent (leaseAbsentFrom (GF := GF) γl m id) := by
  unfold leaseAbsentFrom; infer_instance

/-- **`ks` are the keys of the lease `l` of `id` at an index no earlier than `m`** (persistent):
the keys the item map attaches to `id` there, where the lease map has `l`; that item map's cost
fact (C′: `itemCostLt`, which bounds the keys' cost, `leaseKeysFrom_cost`, and gives them short,
`leaseKeysFrom_short`). -/
def leaseKeysFrom (γl : GName) (m : Nat) (id : w64) (l : Loc) (ks : List GoString) : IProp GF :=
  iprop(∃ (i : Nat) (σ : LSnap),
    ⌜m ≤ i ∧ σ.1.lookup id = some l ∧ (∀ k : GoString, k ∈ ks ↔ σ.2.1.lookup ⟨k⟩ = some id) ∧
      itemCostLt (receiptBound GF) σ.2.1⌝ ∗ lessorAt γl i σ)

instance leaseKeysFrom_persistent (γl : GName) (m : Nat) (id : w64) (l : Loc) (ks : List GoString) :
    Persistent (leaseKeysFrom (GF := GF) γl m id l ks) := by
  unfold leaseKeysFrom; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]


/-- A smaller lower bound. -/
theorem lessorLb_le (γl : GName) {m : Nat} (m' : Nat) (h : m' ≤ m) :
    lessorLb (GF := GF) γl m ⊢ lessorLb γl m' := by
  unfold lessorLb
  iintro ⟨%γr, %hs, #Hp, #Hlb, %Hm⟩
  iexists γr, hs; iframe Hp Hlb; ipureintro; omega

/-- **A reader takes a lower bound of the history** (the current one: the history's last index). -/
theorem lessorLb_get (γl : GName) (E : CoPset) (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ⊢ |={E}=> ∃ m : Nat, lessorLb γl m := by
  unfold lessorRdInv lessorLb
  iintro ⟨%γr, #Hp, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  iunfold lessorRdBody at Hi
  icases Hi with ⟨%hs, %Sm, >Ha, HS, >%Hok, >%Hmono, Hids⟩
  ihave #Hlb := monoListLbOwn_get γr.1 _ hs $$ Ha
  imod Hclose $$ [Ha HS Hids] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm; iframe Ha HS Hids; ipureintro; exact ⟨Hok, Hmono⟩
  imodintro
  iexists hs.length - 1, γr, hs
  iframe Hp Hlb
  ipureintro
  have : hs ≠ [] := Hok.2.1
  have : 0 < hs.length := List.length_pos_iff.2 this
  omega

/-- **A lease found at an index no earlier than `m` raises the bound** to that index. -/
theorem leaseLiveFrom_lb (γl : GName) (m : Nat) (id : w64) (l : Loc) :
    leaseLiveFrom (GF := GF) γl m id l ⊢ ∃ m' : Nat, ⌜m ≤ m'⌝ ∗ lessorLb γl m' ∗
      leaseLiveFrom γl m' id l := by
  unfold leaseLiveFrom lessorAt lessorLb monoListIdxOwn
  iintro #⟨%i, %σ, %Hi, %γr, #Hp, %hs, %Hhs, #Hlb⟩
  iexists i
  isplitr
  · ipureintro; exact Hi.1
  isplitr
  · iexists γr, hs; iframe Hp Hlb; ipureintro
    exact (List.getElem?_eq_some_iff.1 Hhs).1
  iexists i, σ
  isplitr
  · ipureintro; exact ⟨Nat.le_refl i, Hi.2⟩
  iexists γr; iframe Hp; iexists hs; iframe Hlb; ipureintro; exact Hhs

/-- **The snapshot `σ` keeps the snapshot `τ`'s leases at their TTLs** (the lease-expiry plan's
R5): every lease of `σ` is `τ`'s under the same id, at the same TTL, and `σ` has a TTL exactly for
its live ids (`Revoke`'s, `Attach`'s and `Detach`'s snapshots of the last one). -/
def tieSub (τ σ : LSnap) : Prop :=
  (∀ (id : w64) (l : Loc), σ.1.lookup id = some l →
    τ.1.lookup id = some l ∧ σ.2.2.lookup id = τ.2.2.lookup id) ∧
  ∀ id : w64, (σ.2.2.lookup id).isSome ↔ (σ.1.lookup id).isSome

/-- **A snapshot keeping a tied snapshot's leases at their TTLs is tied.** -/
theorem ttlTie_sub (γl : GName) {τ σ : LSnap} (h : tieSub τ σ) : ttlTie (GF := GF) γl τ ⊢ ttlTie γl σ := by
  unfold ttlTie
  iintro ⟨-, #Hm⟩
  isplitr
  · ipureintro; exact h.2
  have key : (iprop(□ ([∗map] id ↦ l ∈ τ.1, ∃ t : w64, ⌜τ.2.2.lookup id = some t⌝ ∗
      lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t))) : IProp GF) ⊢
      [∗map] id ↦ l ∈ σ.1, ∃ t : w64, ⌜σ.2.2.lookup id = some t⌝ ∗ lsF go!"ttl" l ↦□ t ∗
        ttlRec γl id (sint.Z t) := by
    apply BigSepM.bigSepM_intro
    intro id l hl
    obtain ⟨hτ, heq⟩ := h.1 id l hl
    refine intuitionistically_elim.trans ?_
    refine (BigSepM.bigSepM_lookup (Φ := fun id l => (iprop(∃ t : w64,
      ⌜τ.2.2.lookup id = some t⌝ ∗ lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t)) : IProp GF))
      (show Iris.Std.PartialMap.get? τ.1 id = some l from hτ)).trans ?_
    iintro ⟨%t, %ht, #H, #Hr⟩
    iexists t; iframe H Hr; ipureintro; rw [heq]; exact ht
  iapply key
  imodintro
  iexact Hm

/-- **The snapshot's TTLs with a lease of `id` removed** (`Revoke`'s). -/
theorem tieSub_delete (M : GMap w64 Loc) (I I' : GMap LeaseItem w64) (T : GMap w64 w64)
    (id : w64) (hT : ∀ x : w64, (T.lookup x).isSome ↔ (M.lookup x).isSome) :
    tieSub (M, I, T) (M.delete id, I', T.delete id) := by
  refine ⟨fun x l h => ?_, fun x => ?_⟩
  · by_cases hx : id = x
    · subst hx; simp at h
    · rw [GMap.lookup_delete_ne _ hx] at h
      exact ⟨h, by simp only [GMap.lookup_delete_ne _ hx]⟩
  · by_cases hx : id = x
    · subst hx; simp [GMap.lookup_delete]
    · simp only [GMap.lookup_delete_ne _ hx]; exact hT x

/-- **The snapshot's TTLs with only its item map changed** (`Attach`'s, `Detach`'s). -/
theorem tieSub_items (M : GMap w64 Loc) (I I' : GMap LeaseItem w64) (T : GMap w64 w64)
    (hT : ∀ x : w64, (T.lookup x).isSome ↔ (M.lookup x).isSome) :
    tieSub (M, I, T) (M, I', T) :=
  ⟨fun _ _ h => ⟨h, rfl⟩, hT⟩

/-- A tied snapshot has a TTL exactly for its live ids. -/
theorem ttlTie_dom (γl : GName) (σ : LSnap) :
    ttlTie (GF := GF) γl σ ⊢ ⌜∀ id : w64, (σ.2.2.lookup id).isSome ↔ (σ.1.lookup id).isSome⌝ := by
  unfold ttlTie
  iintro ⟨%H, -⟩
  ipureintro; exact H

/-- **A lease joining a tied snapshot at its `ttl` field's value** (R5: `Grant`'s snapshot), with (#90 pg53 (B))
its TTL record. -/
theorem ttlTie_insert (γl : GName) (M : GMap w64 Loc) (I I' : GMap LeaseItem w64) (T : GMap w64 w64)
    (id : w64) (l : Loc) (t : w64) (hid : M.lookup id = none) :
    ttlTie (GF := GF) γl (M, I, T) ∗ lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t) ⊢
      ttlTie γl ((M.insert id l, I', T.insert id t) : LSnap) := by
  unfold ttlTie
  iintro ⟨⟨%Hd, #Hm⟩, #Ht, #Hr⟩
  isplitr
  · ipureintro
    intro x
    simp only [GMap.lookup_insert_is_Some]
    rw [Hd x]
  iapply (BigSepM.bigSepM_insert (Φ := fun i x => (iprop(∃ t' : w64,
    ⌜(T.insert id t).lookup i = some t'⌝ ∗ lsF go!"ttl" x ↦□ t' ∗ ttlRec γl i (sint.Z t')) : IProp GF))
    (show Iris.Std.PartialMap.get? M id = none from hid)).2
  isplitr
  · iexists t; iframe Ht Hr; ipureintro; simp [GMap.lookup_insert_eq_iff]
  iapply (BigSepM.bigSepM_mono (Φ := fun i x => (iprop(∃ t' : w64,
    ⌜T.lookup i = some t'⌝ ∗ lsF go!"ttl" x ↦□ t' ∗ ttlRec γl i (sint.Z t')) : IProp GF)) ?_) $$ Hm
  intro i x hx
  iintro ⟨%t', %ht', #H, #H2⟩
  iexists t'; iframe H H2; ipureintro
  have hne : id ≠ i := by
    rintro rfl; have : M.lookup id = some x := hx; rw [hid] at this; cases this
  rw [GMap.lookup_insert_ne _ _ hne]; exact ht'

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`ls` is the lease map at the index `i`** (persistent; the lease-read plan, 2026-10-31): its
pairs `(l, id)` are the map's there, each id once. What `Leases()` returns, in some order. -/
def leaseMapAt (γl : GName) (i : Nat) (ls : List (Loc × w64)) : IProp GF :=
  iprop(∃ σ : LSnap, ⌜(ls.map Prod.snd).Nodup ∧
      ∀ (id : w64) (l : Loc), (l, id) ∈ ls ↔ σ.1.lookup id = some l⌝ ∗ lessorAt γl i σ)

instance leaseMapAt_persistent (γl : GName) (i : Nat) (ls : List (Loc × w64)) :
    Persistent (leaseMapAt (GF := GF) γl i ls) := by
  unfold leaseMapAt; infer_instance

/-- **`ids` are the live leases' ids at the index `i`** (persistent): each once. -/
def leaseIdsAt (γl : GName) (i : Nat) (ids : List w64) : IProp GF :=
  iprop(∃ σ : LSnap, ⌜ids.Nodup ∧ ∀ id : w64, id ∈ ids ↔ (σ.1.lookup id).isSome⌝ ∗ lessorAt γl i σ)

instance leaseIdsAt_persistent (γl : GName) (i : Nat) (ids : List w64) :
    Persistent (leaseIdsAt (GF := GF) γl i ids) := by
  unfold leaseIdsAt; infer_instance

/-! ### The lessor's mode (the lease-grant plan's D2, 2026-11-02)

A lessor's history is **monotone** (no lease ever leaves its map, `histMono`) in the mode its
creator picks (`NewLessor`'s `mono`); the other mode admits `Revoke` and `Recover`. A server whose
cluster grants leases and revokes none (the KV names' `lg`) creates its lessor monotone: a lease it
grants is then listed by every later `Leases()` (`leaseGrantedAt_listed`). -/

/-- **The lessor `γl`'s mode is `mono`** (persistent; pinned with its reader-side names). -/
def lessorModeIs (γl : GName) (mono : Bool) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ ⌜γr.2.2.1 = mono⌝)

instance lessorModeIs_persistent (γl : GName) (mono : Bool) :
    Persistent (lessorModeIs (GF := GF) γl mono) := by
  unfold lessorModeIs; infer_instance

/-- **The lessor `γl` may revoke** (the mode not monotone): what `Revoke` and `Recover` take. -/
abbrev lessorRevocable (γl : GName) : IProp GF := lessorModeIs γl false

/-- **The lease `id` was granted at the index `i` of the monotone lessor `γl`'s history**
(persistent): live in its lease map there, so at every later index (`histMono`). -/
def leaseGrantedAt (γl : GName) (i : Nat) (id : w64) : IProp GF :=
  iprop(lessorModeIs γl true ∗ ∃ σ : LSnap, ⌜(σ.1.lookup id).isSome⌝ ∗ lessorAt γl i σ)

instance leaseGrantedAt_persistent (γl : GName) (i : Nat) (id : w64) :
    Persistent (leaseGrantedAt (GF := GF) γl i id) := by
  unfold leaseGrantedAt; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]


/-- A granted lease's index is a lower bound of the history (what a reader's `Leases()` takes). -/
theorem leaseGrantedAt_lb (γl : GName) (i : Nat) (id : w64) :
    leaseGrantedAt (GF := GF) γl i id ⊢ lessorLb γl i := by
  unfold leaseGrantedAt lessorAt lessorLb monoListIdxOwn
  iintro #⟨-, %σ, -, %γr, #Hp, %hs, %Hhs, #Hlb⟩
  iexists γr, hs; iframe Hp Hlb; ipureintro
  exact (List.getElem?_eq_some_iff.1 Hhs).1

/-- (review M6, 2026-11-02) **Two lower bounds of the history give their maximum**: what combines a
caller's grants (each `leaseGrantedAt_lb`) into the one bound `EtcdServer.LeaseLeases.spec` takes. -/
theorem lessorLb_max (γl : GName) (i j : Nat) :
    lessorLb (GF := GF) γl i ∗ lessorLb γl j ⊢ lessorLb γl (max i j) := by
  iintro ⟨Hi, Hj⟩
  rcases Nat.le_total i j with h | h
  · rw [Nat.max_eq_right h]; iexact Hj
  · rw [Nat.max_eq_left h]; iexact Hi

/-- (review M6) **A grant and a lower bound give the larger bound** (`leaseGrantedAt_lb`,
`lessorLb_max`). -/
theorem leaseGrantedAt_lb_max (γl : GName) (i j : Nat) (id : w64) :
    leaseGrantedAt (GF := GF) γl i id ∗ lessorLb γl j ⊢ lessorLb γl (max i j) := by
  iintro ⟨Hg, Hj⟩
  iapply lessorLb_max
  isplitl [Hg]
  · iapply leaseGrantedAt_lb; iexact Hg
  · iexact Hj

/-- **A live lease of a monotone lessor was granted** at its index. -/
theorem leaseGrantedAt_of_live (γl : GName) (m : Nat) (id : w64) (l : Loc) :
    lessorModeIs (GF := GF) γl true ∗ leaseLiveFrom γl m id l ⊢
      ∃ i : Nat, ⌜m ≤ i⌝ ∗ leaseGrantedAt γl i id := by
  unfold leaseLiveFrom leaseGrantedAt
  iintro #⟨Hm, %i, %σ, %Hi, Hat⟩
  iexists i
  isplitr
  · ipureintro; exact Hi.1
  iframe Hm
  iexists σ; iframe Hat; ipureintro; rw [Hi.2]; rfl

/-- The ids of `leaseIdsAt` are distinct. -/
theorem leaseIdsAt_nodup (γl : GName) (i : Nat) (ids : List w64) :
    leaseIdsAt (GF := GF) γl i ids ⊢ ⌜ids.Nodup⌝ := by
  unfold leaseIdsAt
  iintro ⟨%σ, %H, -⟩
  ipureintro; exact H.1

/-- Each lease of `leaseMapAt` is live there. -/
theorem leaseMapAt_live (γl : GName) (i : Nat) (ls : List (Loc × w64)) :
    leaseMapAt (GF := GF) γl i ls ⊢ [∗list] x ∈ ls, leaseLiveFrom γl i x.2 x.1 := by
  iintro #Hm
  iunfold leaseMapAt at Hm
  icases Hm with ⟨%σ, %H, #Hat⟩
  have key : □ lessorAt (GF := GF) γl i σ ⊢ [∗list] x ∈ ls, leaseLiveFrom γl i x.2 x.1 := by
    apply BigSepL.bigSepL_intro
    intro k x hk
    refine intuitionistically_elim.trans ?_
    iintro #Hat
    iunfold leaseLiveFrom
    iexists i, σ
    iframe Hat
    ipureintro
    exact ⟨Nat.le_refl i, (H.2 x.2 x.1).1 (List.mem_of_getElem? hk)⟩
  iapply key
  imodintro
  iexact Hat

/-- `leaseMapAt` of a permutation. -/
theorem leaseMapAt_perm (γl : GName) (i : Nat) {ls ls' : List (Loc × w64)} (h : ls ≡ₚ ls') :
    leaseMapAt (GF := GF) γl i ls ⊢ leaseMapAt γl i ls' := by
  iintro #Hm
  iunfold leaseMapAt at Hm
  icases Hm with ⟨%σ, %H, #Hat⟩
  iunfold leaseMapAt
  iexists σ
  iframe Hat
  ipureintro
  exact ⟨(h.map Prod.snd).nodup_iff.1 H.1, fun id l => (h.mem_iff).symm.trans (H.2 id l)⟩

/-- The ids of `leaseMapAt`'s leases. -/
theorem leaseMapAt_ids (γl : GName) (i : Nat) (ls : List (Loc × w64)) :
    leaseMapAt (GF := GF) γl i ls ⊢ leaseIdsAt γl i (ls.map Prod.snd) := by
  iintro #Hm
  iunfold leaseMapAt at Hm
  icases Hm with ⟨%σ, %H, #Hat⟩
  iunfold leaseIdsAt
  iexists σ
  iframe Hat
  ipureintro
  refine ⟨H.1, fun id => ?_⟩
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    rw [(H.2 x.2 x.1).1 hx]; rfl
  · intro hs
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
    exact List.mem_map.2 ⟨(l, id), (H.2 id l).2 hl, rfl⟩

/-- **The keys a reader read are short** (every key of a snapshot's item map is). -/
theorem leaseKeysFrom_short (γl : GName) (m : Nat) (id : w64) (l : Loc) (ks : List GoString) :
    leaseKeysFrom (GF := GF) γl m id l ks ⊢ ⌜∀ k ∈ ks, k.length < 2 ^ 63 - 1⌝ := by
  unfold leaseKeysFrom
  iintro ⟨%i, %σ, %H, -⟩
  ipureintro
  intro k hk
  have h := itemKeysShort_of_cost H.2.2.2 ⟨k⟩ id ((H.2.2.1 k).1 hk)
  simp only at h
  omega

/-- **The keys a reader read cost less than the receipt bound** (C′): distinct keys of a snapshot's
item map, which has the cost fact. -/
theorem leaseKeysFrom_cost (γl : GName) (m : Nat) (id : w64) (l : Loc) (ks : List GoString)
    (hnd : ks.Nodup) :
    leaseKeysFrom (GF := GF) γl m id l ks ⊢ ⌜keysCost ks < receiptBound GF ∧ keysCost ks < 2 ^ 62⌝ := by
  unfold leaseKeysFrom
  iintro ⟨%i, %σ, %H, -⟩
  ipureintro
  have h := keysCost_le_itemCost σ.2.1 ks hnd (fun k hk => by rw [(H.2.2.1 k).1 hk]; rfl)
  exact ⟨Nat.lt_of_le_of_lt h H.2.2.2.1, Nat.lt_of_le_of_lt h H.2.2.2.2⟩

/-- **The lease owner's half of the item set of the lease `l`** (of id `id`), which is what the
item map `I` attaches to `id` (unit T3, L2b). -/
def leaseItemsOwn (l : Loc) (I : GMap LeaseItem w64) (id : w64) : IProp GF :=
  iprop(∃ (sm : Loc) (S : GMap LeaseItem Unit), lsF go!"itemSet" l ↦{DFrac.own (1 : Qp).half} sm ∗
    sm ↦${DFrac.own (1 : Qp).half} S ∗ ⌜itemsFor I id S⌝)

/-- **The clock facts of an anchor `a`** (needs the clock extension): a bound of this boot's clock
(`machineClockLb a.mono`), real time reached at the reading (`realTimeLb a.τ`), `time`'s `startNano` `a.s`,
and the reading itself, one of this boot's readings in S2's history (`Clock.bootReading`, Perennial
`clock-hist/2026-12-07`; `notes/lease-timing-s5.md` §15), against which a later reading of the boot is within
the drift bound (`Clock.readingDrift`). -/
def anchorAt [ExtSemantics clockExt] [ClockSemOk] [hX : HasExt clockExt] (a : Clock.ClockAnchor) : IProp GF :=
  iprop(machineClockLb a.mono ∗ realTimeLb a.τ ∗
    globalAddr _root_.Perennial.time.startNano ↦□ a.s ∗ Clock.bootReading (a.mono, a.τ))

instance anchorAt_persistent [S : ExtSemantics clockExt] [hok : ClockSemOk] [hX : HasExt clockExt] (a : Clock.ClockAnchor) :
    Persistent (anchorAt (GF := GF) a) := by
  unfold anchorAt; infer_instance

/-- **A lease's expiry anchor** (S5 stage A, 2026-12-06; persistent): `none`, or the `Now()` reading
`refresh` computed the expiry from, `anchorAt a`. With the expiry `e` it bounds below the real time at
which the clock reaches `e`: `realExpiry e oa` (`LeaseRealTime.lean`). Kept in `leaseMeta` beside the
lessor's half of `l.expiry` (`notes/lease-timing-s5.md` §11 for how stage B extends it). (S2 swap,
2026-12-06, §12) The clock's ghost state is S2's, which exists in a program whose extensions include
the clock (`HasExt clockExt`, a proposition): the anchor holds that fact (`∃ _ : HasExt clockExt`)
rather than every definition reaching `leaseMeta` taking it as an instance; a proof with the instance
gets the facts at it (`leaseAnchor_some_elim`, by proof irrelevance). (The clock-generic sweep, merged
2026-12-08) The anchor also holds the clock's semantics it was read at (`∃ S`, with `ClockSemOk`), the
one `HasExt` pins (`HasExt.sem_eq`), so the facts hold at any semantics a proof takes. -/
def leaseAnchor (oa : Option Clock.ClockAnchor) : IProp GF :=
  match oa with
  | none => iprop(True)
  | some a => BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
      BIBase.exists fun (hX : HasExt clockExt) => anchorAt (GF := GF) (hX := hX) a

instance leaseAnchor_persistent (oa : Option Clock.ClockAnchor) :
    Persistent (leaseAnchor (GF := GF) oa) := by
  cases oa with
  | none => unfold leaseAnchor; infer_instance
  | some a =>
    unfold leaseAnchor
    refine BI.exists_persistent (h := fun S => ?_) _
    refine BI.exists_persistent (h := fun hok => ?_) _
    refine BI.exists_persistent (h := fun hX => ?_) _
    exact anchorAt_persistent (S := S) (hok := hok) (hX := hX) a

theorem leaseAnchor_none_intro : ⊢ leaseAnchor (GF := GF) none := by
  show ⊢ iprop(True)
  itrivial

/-- A lease's expiry anchor (`leaseAnchor`) is an entry's anchor (`xAnchor`), with `time`'s `startNano`. -/
theorem leaseAnchor_xAnchor (a : Clock.ClockAnchor) :
    leaseAnchor (GF := GF) (some a) ⊢
      xAnchor (a.mono, a.τ) ∗ globalAddr _root_.Perennial.time.startNano ↦□ a.s := by
  simp only [leaseAnchor, anchorAt, xAnchor]
  iintro ⟨%S, %hok, %hX, -, #Hτ, #Hs, #Hb⟩
  iframe Hs
  iexists S, hok, hX
  iframe Hb Hτ

theorem leaseAnchor_some_elim [S : ExtSemantics clockExt] [ClockSemOk] [hXl : HasExt clockExt] (a : Clock.ClockAnchor) :
    leaseAnchor (GF := GF) (some a) ⊢ machineClockLb a.mono ∗ realTimeLb a.τ ∗
      globalAddr _root_.Perennial.time.startNano ↦□ a.s := by
  simp only [leaseAnchor, anchorAt]
  iintro ⟨%S', %hok', %hX', H1, H2, H3, -⟩
  have e : S' = S := hX'.sem_eq.symm.trans hXl.sem_eq
  subst e
  iframe H1 H2 H3

/-- The anchor's reading, one of this boot's (`Clock.bootReading`). -/
theorem leaseAnchor_some_reading [S : ExtSemantics clockExt] [ClockSemOk] [hXl : HasExt clockExt] (a : Clock.ClockAnchor) :
    leaseAnchor (GF := GF) (some a) ⊢ Clock.bootReading (a.mono, a.τ) := by
  simp only [leaseAnchor, anchorAt]
  iintro ⟨%S', %hok', %hX', -, -, -, H⟩
  have e : S' = S := hX'.sem_eq.symm.trans hXl.sem_eq
  subst e
  iexact H

theorem leaseAnchor_some_intro [S : ExtSemantics clockExt] [hok : ClockSemOk] [hX : HasExt clockExt] (a : Clock.ClockAnchor) :
    machineClockLb a.mono ∗ realTimeLb a.τ ∗
      globalAddr _root_.Perennial.time.startNano ↦□ a.s ∗ Clock.bootReading (a.mono, a.τ) ⊢
      leaseAnchor (GF := GF) (some a) := by
  simp only [leaseAnchor, anchorAt]
  iintro H
  iexists S, hok, hX
  iexact H

/-- The bound of this machine's clock an anchor gives (`int64`'s minimum without one). -/
def anchorBound : Option Clock.ClockAnchor → w64
  | none => clockMinReading
  | some a => a.mono

theorem leaseAnchor_bound [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (oa : Option Clock.ClockAnchor) :
    leaseAnchor (GF := GF) oa ⊢ |==> machineClockLb (anchorBound oa) := by
  rcases oa with _ | a <;> simp only [anchorBound]
  · iintro -
    iapply machineClockLb_min
  · iintro H
    icases leaseAnchor_some_elim a $$ H with ⟨#Hlb, -, -⟩
    imodintro
    iexact Hlb

/-- What `l.expiryMu` guards at `q`: half of `l.expiry` at `q` (the other half is the lessor's,
in `leaseMeta`). -/
def leaseExpiry (l : Loc) (q : Qp) : IProp GF :=
  iprop(∃ e : _root_.Perennial.time.Time, lsF go!"expiry" l ↦{DFrac.own q.half} e)

/-- The level of a lease's two reader pools (per-type stage B, r5 §3.3: level 0, every borrow
sequential). -/
abbrev leaseLvl : Nat := 0

def leasePoolN : Namespace := nroot .@ "lease_pool"

/-- The namespace of a lease's pool of `expiryMu`'s reader slots (the lease-read plan). -/
def leaseExpPoolN : Namespace := nroot .@ "lease_exp_pool"

/-- **A lease's expiry pool's invariant** (lease-timing, 2026-12-08; `notes/lease-fix5-race.md`,
"Levels"): `b` copies lent for level-0 tokens (`threadPool.poolInvL`'s), `c` lent for loans of the
lessor's reader pool `γp` (`lrnPool`), deposited here (`ownToks γp c`) and counted by `ownTokAuth γd c`,
and `m` copies left, with `threadBound GF ≤ b + c + m + 1`. A loan's borrower holds the lessor's slot
for it (`lessor.Expired`, whose thread's level-0 token is the lessor pool's), so the lessor pool's
level-0 tokens and this pool's together bound `b + c` (`leaseExp_borrow`). -/
def leaseExpBody (γp γe γd : GName) (R : IProp GF) : IProp GF :=
  iprop(∃ (b c m : Nat), ownTokAuth γe b ∗ levelToks leaseLvl b ∗ ownTokAuth γd c ∗ ownToks γp c ∗
    ([∗list] _x ∈ List.replicate m (), R) ∗ ⌜threadBound GF ≤ b + c + m + 1⌝)

/-- **A lease's expiry pool** (persistent; lease-timing, 2026-12-08): copies of `R` (`l.expiryMu`'s
reader slots) that a level-0 token borrows (`γe` counts those loans) or a loan of the lessor `γl`'s
reader pool (`lessorLoan`, `γd` counts those); with the lessor pool's invariant (`lessorRdInv`'s), whose
level-0 tokens bound the deposited loans. -/
def leaseExpPool (γl γe γd : GName) (R : IProp GF) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ inv leaseExpPoolN (leaseExpBody (lrnPool γr) γe γd R) ∗
    ∃ RL : IProp GF, inv lessorPoolN (lessorPoolBody (lrnPool γr) (lrnStock γr) RL))

instance leaseExpPool_persistent (γl γe γd : GName) (R : IProp GF) :
    Persistent (leaseExpPool (GF := GF) γl γe γd R) := by
  unfold leaseExpPool; infer_instance

/-- A lease of the map (persistent): not nil, its lock guarding its item set, the lessor's
reader-side invariant, and (Part B) a thread pool of its lock's reader slots, at level `leaseLvl`
(0), from which a reader borrows one with its level-0 token (`threadPool.isThreadPoolL`,
Perennial's `ThreadPool.lean`): `Grant` gives it
every slot but the owner's (`closerAt`), `actualMaxReaders - 1 = 2^30 - 2` of them, enough when at
most `2^30 - 1` threads are live (`threadBound GF ≤ 2^30 - 1`, the premise under which the pool
exists: `threadPool.initL` needs `threadBound ≤ n + 1`; found by Part B's Probe). (The lease-read
plan, 2026-10-31) The same of `l.expiryMu`: its guard (`leaseExpiry`) and a pool of its reader
slots, from which `Remaining()` borrows one (`LeaseLeases`' sort, on a gRPC goroutine); `Grant`
gives it every slot but the one whose guard it keeps. (lease-timing, 2026-12-08) The expiry pool
also lends for a loan of the lessor's reader pool (`leaseExpPool`): `lessor.Expired` holds the
lessor's slot while `expired()` read-locks `l.expiryMu`, on one thread token. -/
def isLeaseObj (γl : GName) (l : Loc) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ sync.isRWMutexGuard (lsF go!"mu" l) (leaseItems γl l) ∗ lessorRdInv γl ∗
    sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l) ∗
    □ (⌜threadBound GF ≤ 2 ^ 30 - 1⌝ → ∃ γp : GName,
      threadPool.isThreadPoolL leasePoolN leaseLvl γp (sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l))) ∗
    □ (⌜threadBound GF ≤ 2 ^ 30 - 1⌝ → ∃ γe γd : GName,
      leaseExpPool γl γe γd (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l))))

instance isLeaseObj_persistent (γl : GName) (l : Loc) : Persistent (isLeaseObj (GF := GF) γl l) := by
  unfold isLeaseObj; infer_instance

/-- **The lessor's grant guard** (D19n, 2026-10-18; persistent): the predicate `GA` its caller
chose at `NewLessor`, a saved predicate pinned in the lessor's ghost map. A lease is granted only
with `GA` of its id (`Grant`'s `leaseGranted`); so every lease of the lessor's map, and every
lease its expiry loop sends on `expiredC`, has it. A server whose policy admits no `LeaseGrant`
picks `GA := False`. -/
def lessorGuard (γl : GName) (GA : w64 → IProp GF) : IProp GF :=
  iprop(∃ (lp : Loc) (γga γcl : GName), lessorPinG γl lp γga γcl ∗
    savedPredOwn γga DFrac.discard GA)

instance lessorGuard_persistent (γl : GName) (GA : w64 → IProp GF) :
    Persistent (lessorGuard (GF := GF) γl GA) := by
  unfold lessorGuard; infer_instance

/-- **The lease `id` may be granted** (D19n; persistent): it meets the lessor's grant guard. -/
def leaseGranted (γl : GName) (id : w64) : IProp GF :=
  iprop(∃ GA : w64 → IProp GF, lessorGuard γl GA ∗ □ GA id)

instance leaseGranted_persistent (γl : GName) (id : w64) :
    Persistent (leaseGranted (GF := GF) γl id) := by
  unfold leaseGranted; infer_instance

/-- **The lessor's share `q` of its ghost map's authority**, at the live set `L`, every lease of
which may be granted (D19n); (unit T3) and of its closers' map, at the lease map `M`. -/
def lessorAuth (γl : GName) (q : Qp) (lp : Loc) (L : List w64) (M : GMap w64 Loc) : IProp GF :=
  iprop(∃ (γga γcl : GName) (γr : LessorRdNames), ghostMapAuth γl q (lessorGhost lp γga γcl γr L) ∗
    ghostMapAuth γcl q M ∗
    □ ([∗list] id ∈ L, leaseGranted γl id))

/-! ### The lessor's apply-side state (2026-10-13, unit 9)

`Grant`, `Checkpoint` (and `Promote`, `Demote`, the expiry loop) touch more of the lessor
under `le.mu`: the primary's channel `demotec`, the expiry notifier (a map from lease id to the
queue's item, and a heap of the items by expiry time), the checkpoint heap, the checkpointer, and
of each lease its `remainingTTL` and the lessor's half of its `expiry` (the other half is
`l.expiryMu`'s: `refresh`/`forever` write it holding both locks, `Grant` and the expiry loop read
it under `le.mu` alone, `Remaining` under `l.expiryMu` alone). -/

/-- Swap the elements at `i` and `j` (`h.Swap(i, j)`; unchanged out of range). -/
def listSwap {α : Type} (xs : List α) (i j : Nat) : List α :=
  match xs[i]?, xs[j]? with
  | some a, some b => (xs.set i b).set j a
  | _, _ => xs

/-- A queue item `&LeaseWithTime` at `p`, at share `q`: its `id` (read-only), its `time`, and
its `index` `k` (its position in its queue). -/
def lwtAt (p : Loc) (id : w64) (k : w64) (q : Qp) : IProp GF :=
  iprop(lwF go!"id" p ↦□ id ∗ (∃ t : _root_.Perennial.time.Time, lwF go!"time" p ↦{DFrac.own q} t) ∗
    lwF go!"index" p ↦{DFrac.own q} k)

/-- A `LeaseQueue` value `s` holding the items `xs` (pointer, lease id), at share `q`, each
item's `index` its position (what `heap.Fix(&q, old.index)` needs), with the slice's capacity
(`append`). -/
def queueAt (s : GoSlice) (xs : List (Loc × w64)) (q : Qp) : IProp GF :=
  iprop(s ↦*{DFrac.own q} (xs.map Prod.fst) ∗ ownSliceCap Loc s (DFrac.own q) ∗
    [∗list] k ↦ x ∈ xs, lwtAt x.1 x.2 (W64 k) q)

/-- **The expiry notifier** at `np` (`LeaseExpiredNotifier`), at share `q`, with the map `M`: its map
`m` (lease id to item) is `M` and holds exactly the items of its queue, each under its own id, no item
twice (prove-ps2-newlessor3, 2026-11-21: indexed by `M`, for `Len`, `Peek`, `Unregister` and the
expiry loop's re-registration of an item already queued; `notifierAt` hides it). -/
def notifierAtM (np : Loc) (q : Qp) (M : GMap w64 Loc) : IProp GF :=
  iprop(∃ (mp : Loc) (s : GoSlice) (xs : List (Loc × w64)),
    nF go!"m" np ↦{DFrac.own q} mp ∗ mp ↦${DFrac.own q} M ∗ nF go!"queue" np ↦{DFrac.own q} s ∗
    queueAt s xs q ∗
    ⌜(xs.map Prod.fst).Nodup ∧ ∀ (id : w64) (p : Loc), M.lookup id = some p ↔ (p, id) ∈ xs⌝)

/-- **The expiry notifier** at `np` (`LeaseExpiredNotifier`), at share `q`, at some map. -/
def notifierAt (np : Loc) (q : Qp) : IProp GF :=
  iprop(∃ M : GMap w64 Loc, notifierAtM np q M)

/-- **A granted lease's own state** (`l`, of id `id`) under `le.mu`, at `q` (`leaseMeta` adds the lessor's record of
its expiry): its `ID` and `ttl`
(read-only once granted), its `revokec` (read-only), its `remainingTTL` and the lessor's half
of `expiry`; its `expiryMu` guards the other half; (prove-ps2-renew, 2026-11-21) `revokec` a
close-once channel (`revokeRecv`). (#90 r31, the swap) Its expiry is `forever` (the zero `Time`, what
`initAndRecover` writes): the lessor's time share records it at `forever`, which needs no history. (#90 r35, H4)
Its `remainingTTL` is `0`: `Grant` writes `0`, `Checkpoint` (the only other writer) only `0` (its premise; no
deployment checkpoints), `Recover` and `NewLessor` the records', each `0` (their premise). -/
def leaseMeta0 (γl : GName) (id : w64) (l : Loc) (q : Qp) : IProp GF :=
  iprop(lsF go!"ID" l ↦□ id ∗ (∃ t : w64, lsF go!"ttl" l ↦□ t) ∗
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeRecv c (ltRevAnc γl id)) ∗
    lsF go!"remainingTTL" l ↦{DFrac.own q} (W64 0) ∗
    (∃ oa : Option Clock.ClockAnchor,
      lsF go!"expiry" l ↦{DFrac.own q.half} (zero_val _root_.Perennial.time.Time) ∗ leaseAnchor oa) ∗
    sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l))

/-- **A live lease's state under the lessor `γl`'s `le.mu`** (`leaseMeta0`, the lease's own state, before the
lessor records it), and (milestone 2d, lease timing stage B) beside its expiry the share `q` of the lessor's record
of it (`xexpFrag`, the expiry map's element whose authority `lessorTimeMu` holds). -/
def leaseMeta (γl : GName) (id : w64) (l : Loc) (q : Qp) : IProp GF :=
  iprop(lsF go!"ID" l ↦□ id ∗ (∃ t : w64, lsF go!"ttl" l ↦□ t) ∗
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeRecv c (ltRevAnc γl id)) ∗
    lsF go!"remainingTTL" l ↦{DFrac.own q} (W64 0) ∗
    (∃ (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor),
      lsF go!"expiry" l ↦{DFrac.own q.half} e ∗ leaseAnchor oa ∗ xexpFrag γl id q (xv e)) ∗
    sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l))

/-- `leaseMeta` at its expiry `e` and anchor `oa` (S5 stage A, 2026-12-06): what `Lease.expired`'s
real-time payload is about (`leaseMeta_at`). -/
def leaseMetaAt (γl : GName) (id : w64) (l : Loc) (q : Qp) (e : _root_.Perennial.time.Time)
    (oa : Option Clock.ClockAnchor) : IProp GF :=
  iprop(lsF go!"ID" l ↦□ id ∗ (∃ t : w64, lsF go!"ttl" l ↦□ t) ∗
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeRecv c (ltRevAnc γl id)) ∗
    lsF go!"remainingTTL" l ↦{DFrac.own q} (W64 0) ∗
    (lsF go!"expiry" l ↦{DFrac.own q.half} e ∗ leaseAnchor oa) ∗
    sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l))

theorem leaseMeta_at (γl : GName) (id : w64) (l : Loc) (q : Qp) :
    leaseMeta (GF := GF) γl id l q ⊣⊢ ∃ e oa, leaseMetaAt γl id l q e oa ∗ xexpFrag γl id q (xv e) := by
  unfold leaseMeta leaseMetaAt
  constructor
  · iintro ⟨#H1, H2, H3, H4, ⟨%e, %oa, H5, H5a, Hx⟩, #H6⟩
    iexists e, oa
    iframe Hx
    isplitr; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5 H5a]; · iframe H5 H5a
    iexact H6
  · iintro ⟨%e, %oa, ⟨#H1, H2, H3, H4, ⟨H5, H5a⟩, #H6⟩, Hx⟩
    isplitr; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5 H5a Hx]; · iexists e, oa; iframe H5 H5a Hx
    iexact H6

/-! ### `demotec`, the primary's channel (prove-ps2-lease, 2026-11-21)

`Promote` makes `demotec` (`make(chan struct{})`, under the write lock), `Demote` closes it and sets
it to `nil` (under the write lock), `Renew` receives on the value it read under the read lock
(after releasing it). Nothing is ever sent on it. Each such channel is a broadcast channel of its
own (`onceChanInv`: its state in an invariant, so that any receiver can step it; closed at most
once, by the holder of its token, `token γt`, which the invariant takes at the close). The token of
the current channel is in an invariant of the lessor (`demoteOuter`), tied to the field's value by
a ghost variable (`γr.2.2.2.2.2.2.1`) of which `le.mu` holds half (`demoteTie`): `Demote`, holding the
whole of it under the write lock, takes the token out, closes, and sets the variable to `nil`
before storing `nil`. (Not Perennial's `ownBroadcastChan`, which is stated at `HasLC.hasLC` only,
where the lessor's invariant is at any `hlc`.) -/

/-- **The lessor's `demotec` invariant** (ghost variable `γd`): half of the variable at `dc`, and,
unless `dc` is `nil`, `dc` is a `demotec` channel whose close token is here. -/
def demoteOuter (γd : GName) : IProp GF :=
  iprop(∃ dc : GoChan, ghostVar γd (1 : Qp).half dc ∗
    (⌜dc = chan.nil⌝ ∨ ∃ γt : GName, onceRecv dc γt ∗ token γt))

/-- **`le.mu`'s share `q` of the `demotec` variable** of the lessor `γl`, at the field's value `dc`,
and the invariant that holds its other half. -/
def demoteTie (γl : GName) (q : Qp) (dc : GoChan) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ ghostVar γr.2.2.2.2.2.2.1 q.half dc ∗
    inv demoteOuterN (demoteOuter γr.2.2.2.2.2.2.1))

/-- **The lessor's `stopC`** (persistent; prove-ps2-renew, 2026-11-21): read-only (`newLessor` sets
it, `lessor.go:238`), a close-once channel (`Stop` closes it with `lessorStopTok`'s token; `Renew` and
the expiry loop receive on it). -/
def lessorStopRecv (lp : Loc) : IProp GF :=
  iprop(∃ (c : GoChan) (γt : GName), lF go!"stopC" lp ↦□ c ∗ onceRecv c γt)

instance lessorStopRecv_persistent (lp : Loc) : Persistent (lessorStopRecv (GF := GF) lp) := by
  unfold lessorStopRecv; infer_instance

/-! ### The expiry notifier's cell (prove-ps2-newlessor3, 2026-11-21)

The expiry loop (`expireExists`, `lessor.go:681-711`) writes the notifier (`Unregister`,
`RegisterOrUpdate`, an item's `time`) holding only `le.mu`'s read lock; every other reader leaves it
alone, and the writers (`Grant`, `Renew`, `Promote`, `Demote`, `Recover`) write it under the write
lock. So the notifier is not in `le.mu`'s fractional resource but in a cell (`notifCell`). Idle, the
cell holds half of the field `leaseExpiredNotifier` (the other half is `le.mu`'s, `lessorExtra`), the
whole notifier the field points to, and the whole ghost variable `γk`. Its taker takes all three and
leaves half of `γk` at its kind (`false` a writer, `true` the loop) with a deposit: a writer the
whole ghost variable `γx` (its `notifShare` at `1`), the loop its reader's share of `γx` (`rfrac`,
every reader's) and its token `γy` (`notifRTok`, exclusive). A writer cannot take the cell from the
loop, nor the loop from a writer (`1 + rfrac > 1`), nor the loop from itself (its token), nor a writer
from a writer (`1 + 1 > 1`); the taker gives it back with its half of `γk`, which names its deposit. -/

def notifN : Namespace := nroot .@ "lessor_notifier"

/-- **The expiry notifier's cell** of the lessor at `lp` (`γx` the shares' ghost variable, `γy` the
loop's token, `γk` the taker's kind): idle (half the field at `np`, the notifier at `np` whole, `γk`
whole), taken by a writer, or by the loop. -/
def notifCell (lp : Loc) (γx γy γk : GName) : IProp GF :=
  iprop((∃ (np : Loc) (k : Bool), lF go!"leaseExpiredNotifier" lp ↦{DFrac.own (1 : Qp).half} np ∗
      notifierAt np 1 ∗ ghostVar γk 1 k) ∨
    (ghostVar γk (1 : Qp).half false ∗ ghostVar γx 1 ()) ∨
    (ghostVar γk (1 : Qp).half true ∗ token γy ∗ ghostVar γx sync.rfrac ()))

/-- The cell's invariant, at the reader-side names `γr`. -/
abbrev notifInv (lp : Loc) (γr : LessorRdNames) : IProp GF :=
  inv notifN (notifCell lp γr.2.2.2.2.2.2.2.1 γr.2.2.2.2.2.2.2.2.1 γr.2.2.2.2.2.2.2.2.2.1)

/-- **`le.mu`'s share `q` of the expiry notifier** of the lessor `γl` at `lp`: the share `q` of the
cell's ghost variable `γx`, and the cell. -/
def notifShare (lp : Loc) (γl : GName) (q : Qp) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ ghostVar γr.2.2.2.2.2.2.2.1 q () ∗ notifInv lp γr)

/-- **The expiry loop's token** (exclusive): `NewLessor` gives it to `runLoop`, which takes the
notifier's cell with it under the read lock. -/
def notifRTok (γl : GName) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ token γr.2.2.2.2.2.2.2.2.1)

/-- **The cell taken** by a taker of kind `k` (`false` a writer, `true` the loop): its half of `γk`,
which names its deposit, and the cell. -/
def notifTaken (lp : Loc) (γl : GName) (k : Bool) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ ghostVar γr.2.2.2.2.2.2.2.2.2.1 (1 : Qp).half k ∗
    notifInv lp γr)

/-- (#90 r32, the swap) **While primary, the lessor's `minLeaseTTL` is in fix12's cap** (`[0, MaxLeaseTTL]`, the first
conjunct of `Promote`'s class `xClass`, which `Promote` takes and records here when it sets `demotec`): what a primary
`Grant`'s refresh needs of the TTL it adds (`grantTTL mt ttl` in the cap, so the record's tie and wall bound hold,
`lessorTimeMuT_grant`). Persistent; `Demote` sets `demotec` to nil, where it is vacuous. -/
def lessorMtTie (lp : Loc) (dc : GoChan) : IProp GF :=
  iprop(⌜dc = chan.nil⌝ ∨ ∃ mt : w64, lF go!"minLeaseTTL" lp ↦□ mt ∗ ⌜0 ≤ sint.Z mt ∧ sint.Z mt ≤ 946080000⌝)

instance lessorMtTie_persistent (lp : Loc) (dc : GoChan) : Persistent (lessorMtTie (GF := GF) lp dc) := by
  unfold lessorMtTie; infer_instance

/-- `lessorMtTie` when not primary. -/
theorem lessorMtTie_nil (lp : Loc) : ⊢ lessorMtTie (GF := GF) lp chan.nil := by
  unfold lessorMtTie
  ileft; ipureintro; rfl

/-- (#90 r38) **A live lease's TTL word `tw` against the lessor's `minLeaseTTL` `mt`**: at least `mt` (`Grant` and
`Recover` raise to it), and in fix12's cap or `mt` itself. With `mt` in the cap (`Promote`'s premise) it puts `tw` in
the cap (`ttlInv_cap`). (#90 T1, coordinator-E #84 7641444073) And `mt` at least one second (`lessorCfg`'s), so that a
live lease's TTL is positive (`ttlInv_pos`, `Renew`'s answer). -/
def ttlInv (mt tw : w64) : Prop := 1 ≤ sint.Z mt ∧ sint.Z mt ≤ sint.Z tw ∧ (sint.Z tw ≤ 946080000 ∨ tw = mt)

theorem ttlInv_cap {mt tw : w64} (h : ttlInv mt tw) (h1 : 0 ≤ sint.Z mt) (h2 : sint.Z mt ≤ 946080000) :
    0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000 := by
  rcases h with ⟨-, ha, hb | hb⟩
  · omega
  · subst hb; omega

/-- A TTL in the cap raised to `mt` (`grantTTL mt x`, `Grant`'s and `Recover`'s raise, unfolded) is in `ttlInv mt`. -/
theorem ttlInv_raise (mt x : w64) (hx : sint.Z x ≤ 946080000) (h1 : 1 ≤ sint.Z mt) :
    ttlInv mt (if sint.Z x < sint.Z mt then mt else x) := by
  unfold ttlInv
  split
  · exact ⟨h1, Int.le_refl _, Or.inr rfl⟩
  · exact ⟨h1, by omega, Or.inl hx⟩

/-- (#90 T1) **A live lease's TTL is positive**: at least `mt`, at least one second. -/
theorem ttlInv_pos {mt tw : w64} (h : ttlInv mt tw) : 0 < sint.Z tw := by
  obtain ⟨h1, h2, -⟩ := h; omega

/-- (#90 r38) **Every live lease's TTL word in `ttlInv`** against the lessor's `minLeaseTTL` (persistent, the third
part of `lessorExtra`'s read-only pair): kept by `Grant` (its cap check and the raise to `minLeaseTTL`) and `Recover`
(the records' TTLs in the cap, its premise), read by `Promote` (`xTtlsCapped`, with its premise on `minLeaseTTL`). -/
def lessorTtls (lp : Loc) (M : GMap w64 Loc) : IProp GF :=
  iprop([∗map] _id ↦ l ∈ M, ∃ tw mt : w64, lsF go!"ttl" l ↦□ tw ∗ lF go!"minLeaseTTL" lp ↦□ mt ∗ ⌜ttlInv mt tw⌝)

instance lessorTtls_persistent (lp : Loc) (M : GMap w64 Loc) : Persistent (lessorTtls (GF := GF) lp M) := by
  unfold lessorTtls; infer_instance

theorem lessorTtls_empty (lp : Loc) : ⊢ lessorTtls (GF := GF) lp ∅ := by
  unfold lessorTtls
  iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial

theorem lessorTtls_insert (lp : Loc) (M : GMap w64 Loc) (id : w64) (l : Loc) (tw mt : w64)
    (hM : M.lookup id = none) (h : ttlInv mt tw) :
    lessorTtls (GF := GF) lp M ∗ lsF go!"ttl" l ↦□ tw ∗ lF go!"minLeaseTTL" lp ↦□ mt ⊢
      lessorTtls lp (M.insert id l) := by
  unfold lessorTtls
  iintro ⟨#HM, #Ht, #Hm⟩
  iapply (BigSepM.bigSepM_insert (Φ := fun _ l => iprop(∃ tw mt : w64, lsF go!"ttl" l ↦□ tw ∗
    lF go!"minLeaseTTL" lp ↦□ mt ∗ ⌜ttlInv mt tw⌝)) hM).2
  iframe HM
  iexists tw, mt; iframe Ht Hm; ipureintro; exact h

theorem lessorTtls_delete (lp : Loc) (M : GMap w64 Loc) (id : w64) (l : Loc) (hM : M.lookup id = some l) :
    lessorTtls (GF := GF) lp M ⊢ lessorTtls lp (M.delete id) := by
  unfold lessorTtls
  iintro #HM
  icases (BigSepM.bigSepM_delete (Φ := fun _ l => iprop(∃ tw mt : w64, lsF go!"ttl" l ↦□ tw ∗
    lF go!"minLeaseTTL" lp ↦□ mt ∗ ⌜ttlInv mt tw⌝)) hM).1 $$ HM with ⟨-, #H⟩
  iexact H

/-- (#90 T1) **A live lease's TTL word is positive** (`ttlInv_pos`): `Renew`'s answer. -/
theorem lessorTtls_pos (lp : Loc) (M : GMap w64 Loc) (id : w64) (l : Loc) (t : w64) (hM : M.lookup id = some l) :
    lessorTtls (GF := GF) lp M ∗ lsF go!"ttl" l ↦□ t ⊢ ⌜0 < sint.Z t⌝ := by
  unfold lessorTtls
  iintro ⟨#HM, #Ht⟩
  ihave ⟨%tw, %mt, #Htw, -, %hi⟩ := BigSepM.bigSepM_lookup hM $$ HM
  ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ Ht Htw
  subst Heq
  ipureintro; exact ttlInv_pos hi

/-- **The lessor's apply-side fields** under `le.mu` at `q`, for its lease map `M`: `demotec`,
the expiry notifier, the checkpoint heap (a queue of fresh items, any ids), the checkpointer
`cp`, `nil` (no checkpointer is installed: `NewLessor.spec`; stage B3, 2026-11-12), and every granted lease's `leaseMeta`; (D22 receiver epochs, S7c, 2026-10-23) half the
fraction of the backend `b` (the other half its user's, `lessorBeOn`: `Recover` replaces it);
(prove-ps2-lease, 2026-11-21) and the share `q` of `demotec`'s ghost variable at its value (`demoteTie`);
(prove-ps2-renew, 2026-11-21) and `stopC`'s receive side (`lessorStopRecv`, read-only: here so that
`Renew`, which holds only the lessor's invariant, reaches it); (prove-ps2-newlessor3, 2026-11-21)
the expiry notifier through its cell: half the field's share (`q/2`) and the cell's share
(`notifShare`), the notifier itself in the cell (until then `↦{q} np ∗ notifierAt np q`, which the
expiry loop, a reader that writes the notifier, cannot use); (lease timing stage B, 2026-12-08) and its share of
the time ghost (`lessorTimeMu`); (#90 r32) with `stopC`'s receive side, `lessorMtTie` (`minLeaseTTL` in the cap
while primary); (#90 r38) and `lessorTtls` (every live lease's TTL in `ttlInv` against `minLeaseTTL`). -/
def lessorExtra (lp : Loc) (γl : GName) (M : GMap w64 Loc) (q : Qp) : IProp GF :=
  iprop(∃ (dc : GoChan) (np : Loc) (h : GoSlice) (hx : List (Loc × w64)) (b : GoInterface),
    lF go!"demotec" lp ↦{DFrac.own q} dc ∗
    lF go!"leaseExpiredNotifier" lp ↦{DFrac.own q.half} np ∗ notifShare lp γl q ∗
    lF go!"leaseCheckpointHeap" lp ↦{DFrac.own q} h ∗ queueAt h hx q ∗
    lF go!"cp" lp ↦{DFrac.own q} func.nil ∗
    ([∗map] id ↦ l ∈ M, leaseMeta γl id l q) ∗
    lF go!"b" lp ↦{DFrac.own q.half} b ∗ demoteTie γl q dc ∗
    (lessorStopRecv lp ∗ lessorMtTie lp dc ∗ lessorTtls lp M) ∗
    lessorTimeMuT γl M dc q)

/-- **What `le.mu` guards** at fraction `q`: the lease map `M` (whose domain is the live set
`L`; the lessor's share of it, `q/2`, and of the ghost map's authority), half of the item map
(`q/2`: unit T3, L2b, the other half is the lease owner's, `leaseClosers`), half of
the range deleter (`q/2`: unit T3, the other half is `rdOwn`'s, since `Revoke` reads `le.rd`
after releasing the lock); every lease of the map `isLeaseObj`; (2026-10-13, unit 9) the apply-side fields
(`lessorExtra`); and (lease-keys Part B, 2026-10-31) a share `q/4` of the lessor's history
(`monoListAuthOwn γr.1`, the readers' model: `lessorRdBody` holds `1/4`, `leaseClosers` `1/2`), whose
last snapshot is the map `M` with the item map `I`: a writer under the lock with the owner's half
(`Grant`, `Revoke`, `Recover`) appends to it; and (the lease-read plan, 2026-10-31) the persistent
time receipt `⧖ |M|` (`M`'s leases were inserted by as many steps), which bounds the map by the
execution's (`preceipt_lt`: `|M| < receiptBound GF`), so `lessor.Leases` can sort them (`sort.Sort`
takes at most `2^62` elements); `Grant` raises it at its insertion (`wp_raise_receipt`); (#90 keepAliveOnce LT A1,
coordinator-E #84 7644658959) and, over the same history, the lease-map tie's lessor half (`lessorLtMu`: half the
anchors at `q`, the tie `ltOk`, their certificates), which `Grant`/`Revoke`/`Recover` extend with the apply thread's
half (`ltOwn`). -/
def lessorMu (lp : Loc) (γl : GName) (q : Qp) : IProp GF :=
  iprop(∃ (lm im : Loc) (M : GMap w64 Loc) (I : GMap LeaseItem w64) (rd : GoFunc)
      (L : List w64),
    lF go!"leaseMap" lp ↦{DFrac.own q} lm ∗ lm ↦${DFrac.own q} M ∗
    lF go!"itemMap" lp ↦{DFrac.own q.half} im ∗ im ↦${DFrac.own q.half} I ∗
    lF go!"rd" lp ↦{DFrac.own q.half} rd ∗
    lessorAuth γl q lp L M ∗ leaseFrag γl q.half L ∗
    ⌜∀ id : w64, id ∈ L ↔ (M.lookup id).isSome⌝ ∗ ⧖ (GMap.size M) ∗
    ([∗map] _id ↦ l ∈ M, isLeaseObj γl l) ∗ lessorExtra lp γl M q ∗
    (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗
      monoListAuthOwn γr.1 q.half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝ ∗
      lessorLtMu γl q hs))

/-- **The lessor** at `lp` with ghost map `γl` (persistent): pinned, its lock's guard. -/
def lessorInv (lp : Loc) (γl : GName) : IProp GF :=
  iprop(⌜lp ≠ null⌝ ∗ lessorPin γl lp ∗ sync.isRWMutexGuard (lF go!"mu" lp) (lessorMu lp γl) ∗
    lessorRdInv γl)

instance lessorInv_persistent (lp : Loc) (γl : GName) :
    Persistent (lessorInv (GF := GF) lp γl) := by
  unfold lessorInv; infer_instance

/-- The lessor's `cluster` `cl` (2026-10-13, unit 9): not nil, its `Version()` returns `nil` or
a read-only version (the server's `RaftCluster`, names-only: a contract). -/
def clusterOk (cl : GoInterface) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜cl = GoInterface.ok ci⌝ ∗
    □ ({{ True }} (App (Val #(methods ci.ty go!"Version" ci.v)) (Val #()))
      {{ (v : Loc), RET #v;
        ⌜v = null⌝ ∨ ∃ ver : github_com.Masterminds.semver.v3.Version, v ↦□ ver }}))

instance clusterOk_persistent (cl : GoInterface) : Persistent (clusterOk (GF := GF) cl) := by
  unfold clusterOk; infer_instance

/-- **The lessor's configuration** (2026-10-13, unit 9; persistent): the fields `newLessor` sets
and nothing writes after (`minLeaseTTL`, `checkpointPersist`, `cluster` with its contract,
`checkpointInterval`, `lg`, `leaseRevokeRate`, positive: `Promote` indexes the sorted leases'
first when there are at least `leaseRevokeRate` of them, so a rate below `1` with no lease panics;
audit B4b, 2026-10-18). (2026-11-10, the user's decision of 2026-11-07, sweep B3-2) The logger
`lg` is nil or a zap logger (`zapLoggerOk`): the lessor logs only through `le.lg != nil` guards
(`scheduleCheckpointIfNeeded`, `findDueScheduledCheckpoints`, `lessor.go:759,797`), and a non-nil
zero `&zap.Logger{}` panics in its `Debug`; until then `lg` was unconstrained. (2026-12-09,
coordinator-E #84 7553499780; r40, #84 7559695191) The minimum TTL `mt` in `[0, MaxLeaseTTL]` (`946080000`,
lease-fix12's, etcdserver's `maxLeaseTTL`; named by its value here, as `lessor.Grant.spec` and
`grantIdsOk` do): a granted lease's TTL `grantTTL mt ttl` is then at most `MaxLeaseTTL`, and `Promote`'s
floor class (`xClass`) needs `0 ≤ mt`; `newLessor` takes it of `cfg.MinLeaseTTL` (`NewLessor.spec`'s
premise; the server's from `lease.minTTLCfg`). -/
def lessorCfg (lp : Loc) : IProp GF :=
  iprop(∃ (mt : w64) (cpp : Bool) (cl : GoInterface) (ci : _root_.Perennial.time.Duration)
      (lg : Loc) (rr : w64),
    lF go!"minLeaseTTL" lp ↦□ mt ∗ ⌜1 ≤ sint.Z mt ∧ sint.Z mt ≤ 946080000⌝ ∗ lF go!"checkpointPersist" lp ↦□ cpp ∗
    lF go!"cluster" lp ↦□ cl ∗ clusterOk cl ∗
    lF go!"checkpointInterval" lp ↦□ ci ∗ lF go!"lg" lp ↦□ lg ∗ (⌜lg = null⌝ ∨ zapLoggerOk lg) ∗
    lF go!"leaseRevokeRate" lp ↦□ rr ∗ ⌜0 < sint.Z rr⌝ ∗
    -- (r41, ledger 2026-12-09 r41) the revoke rate in `[995, 1333333333]` (the default `1000`): `Promote`'s floor class
    -- (`xClass`) and its piled refreshes' no-overflow bound (a target `3·rr/4 ≥ 746`)
    ⌜995 ≤ sint.Z rr ∧ sint.Z rr ≤ 1333333333⌝)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
instance lessorCfg_persistent (lp : Loc) : Persistent (lessorCfg (GF := GF) lp) := by
  unfold lessorCfg; infer_instance

/-- `err` is one of the lessor's error variables `Grant` returns (`ErrLeaseNotFound`,
`ErrLeaseExists`, `ErrLeaseTTLTooLarge`: `leaseErrVar` of the package's facts). -/
def lessorErrIs (err : GoInterface) : IProp GF :=
  iprop(∃ (g : GoString) (e : GoInterfaceOk),
    ⌜g = ErrLeaseNotFound ∨ g = ErrLeaseExists ∨ g = ErrLeaseTTLTooLarge⌝ ∗
    globalAddr g ↦□ GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝)

instance lessorErrIs_persistent (err : GoInterface) : Persistent (lessorErrIs (GF := GF) err) := by
  unfold lessorErrIs; infer_instance

/-- A reader slot of the lessor's lock (`GetLease`, `Lookup`). -/
def lessorRd (lp : Loc) (γl : GName) : IProp GF :=
  sync.ownRWMutex (lF go!"mu" lp) (lessorMu lp γl)

/-- **The range deleter's owner** (unit T3, 2026-10-24): the other half of the lessor's `rd`
field, at `rd`. `SetRangeDeleter` takes it (with the lock's half it writes the field) and
`Revoke` reads the field by it, outside the lock. `NewLessor` gives it at `nil`; mvcc's
constructors set the store's deleter with it. -/
def rdOwn (γl : GName) (rd : GoFunc) : IProp GF :=
  iprop(∃ lp : Loc, lessorPin γl lp ∗ lF go!"rd" lp ↦{DFrac.own (1 : Qp).half} rd)

/-- **The owner's resource of the live lease `l`** (of id `id`; unit T3): half the closers'
map's element (the other half is `leaseRevokers`'), (L2b) its half of the lease's item set (what
the item map `I` attaches to `id`) and a reader slot of the lease's lock (`Keys()`, in
`Revoke`). -/
def closerAt (γl γcl : GName) (I : GMap LeaseItem w64) (id : w64) (l : Loc) : IProp GF :=
  iprop(ghostMapElem γcl id (DFrac.own (1 : Qp).half) l ∗ leaseItemsOwn l I id ∗
    sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l))

/-- **The owner's quarter of the windows' list** (auth-lease S4 item 7b, 2026-11-17), whose open window is `w`. -/
def winOwn (γr : LessorRdNames) (w : Option LWin) : IProp GF :=
  iprop(∃ ws : List LWinRec, monoListAuthOwn γr.2.2.2.2.2.1 Qp.quarter ws ∗ ⌜lastWin ws = w⌝)

/-- **The tie's quarter of the windows' list** (auth-lease S4 item 7b, 2026-11-17; exclusive): `NewLessor` gives it at
`[]`; the apply loop keeps it in its store invariant, so that the list grows (`win_open`, `win_free`) only with the
tie's record. -/
def lessorWinTie (γl : GName) (ws : List LWinRec) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗ monoListAuthOwn γr.2.2.2.2.2.1 Qp.quarter ws)

/-- **The lease owner's closers and items** (unit T3, 2026-10-24): for every lease of the live
set `L`, the closers' map's element (its `*Lease`, which the lessor's map agrees with), the right
to close its `revokec` and (L2b, 2026-10-25) the owner's half of its item set, the items the item
map `I` attaches to it; the owner's half of the item map `I`, every lease of which is live, (Q4 (b), 2026-10-31) every key of which is short; and
(lease-keys Part B, 2026-10-31) half of the lessor's history, whose last snapshot is `(C, I)` (`C`
is `lessorMu`'s map `M`: the two agree through `γcl`'s elements, and with `lessorMu`'s share the last
snapshots are equal), and half of the item-sets map's authority (`γr.2.1`, the item set of each
`*Lease` ever in the history; the other half is `lessorRdBody`'s); (auth-lease S4 item 7b) and the owner's quarter
of the windows' list, whose open window is `w` (`winOwn`). Exclusive, so outside `le.mu`'s fractional invariant. -/
def leaseClosers (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) : IProp GF :=
  iprop(∃ (lp : Loc) (γga γcl : GName) (C : GMap w64 Loc) (im : Loc), lessorPinG γl lp γga γcl ∗
    ⌜∀ id : w64, id ∈ L ↔ (C.lookup id).isSome⌝ ∗
    lF go!"itemMap" lp ↦{DFrac.own (1 : Qp).half} im ∗ im ↦${DFrac.own (1 : Qp).half} I ∗
    ⌜∀ (it : LeaseItem) (id : w64), I.lookup it = some id → id ∈ L⌝ ∗ ⌜itemCostLt (receiptBound GF) I⌝ ∗
    ([∗map] id ↦ l ∈ C, closerAt γl γcl I id l) ∗
    (∃ (γr : LessorRdNames) (hs : List LSnap) (Sm : GMap Loc (GMap LeaseItem Unit)),
      lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗ ⌜∃ T, hs.getLast? = some (C, I, T)⌝ ∗
      ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗ winOwn γr w))

/-- **The lease owner's revokers** (unit T3, 2026-10-25): for every lease of the live set `L`,
the other half of the closers' map's element and the right to close its `revokec`. Apart from
`leaseOwn` (which the store's puts and deletes take): `Revoke` keeps it while it deletes the
lease's keys, so that its half of the element says the lessor's map still has the lease it
looked up (`Grant` and `Revoke` take both). -/
def leaseRevokers (γl : GName) (L : List w64) : IProp GF :=
  iprop(∃ (lp : Loc) (γga γcl : GName) (C : GMap w64 Loc), lessorPinG γl lp γga γcl ∗
    ⌜∀ id : w64, id ∈ L ↔ (C.lookup id).isSome⌝ ∗
    [∗map] id ↦ l ∈ C, ghostMapElem γcl id (DFrac.own (1 : Qp).half) l ∗
      ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c (ltRevAnc γl id))

/-- **The lease owner's half** of the live set: holding it, `L` is the live set (the apply
thread's); (unit T3) with the live leases' closers and (L2b) the item map `I` (item to lease id)
and the live leases' item sets, which agree with it. -/
def leaseOwnW (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) : IProp GF :=
  iprop(leaseFrag γl (1 : Qp).half L ∗ leaseClosers γl L I w)

/-- **The owner can produce its window witness** (auth-lease S4 item 7b F2, 2026-11-17): at any window, the owner's
resource gives `winWit` of its item map (`win_wit`, from the lessor's reader invariant). A layer holding only the
owner's resource (txn's `isTxnLessor`, `DeleteRange`) takes it as a persistent premise. -/
def winWitOk (γl : GName) : IProp GF :=
  iprop(□ (∀ (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin),
    leaseOwnW γl L I w ={⊤}=∗ leaseOwnW γl L I w ∗ winWit γl w I))

instance winWitOk_persistent (γl : GName) : Persistent (winWitOk (GF := GF) γl) := by
  unfold winWitOk; infer_instance

/-- **The lease owner's half with no window open** (auth-lease S4 item 7b: `leaseOwnW … none`). -/
abbrev leaseOwn (γl : GName) (L : List w64) (I : GMap LeaseItem w64) : IProp GF :=
  leaseOwnW γl L I none

/-- The owner's resource at an equal item map. -/
theorem leaseOwn_eq {γl : GName} {L : List w64} {I J : GMap LeaseItem w64} (h : I = J) :
    leaseOwn (GF := GF) γl L I ⊢ leaseOwn γl L J := by
  subst h; exact .rfl

/-- The owner's resource at an equal item map, in a window. -/
theorem leaseOwnW_eq {γl : GName} {L : List w64} {I J : GMap LeaseItem w64} {w : Option LWin} (h : I = J) :
    leaseOwnW (GF := GF) γl L I w ⊢ leaseOwnW γl L J w := by
  subst h; exact .rfl

/-- A reader slot of the lessor of `γl`, wherever it is (`lessorPin`). -/
def lessorRdOf (γl : GName) : IProp GF :=
  iprop(∃ lp : Loc, lessorPin γl lp ∗ lessorRd lp γl)

/-- The level of the lessor's reader pool (per-type stage B, r5 §3.3: level 0, every borrow
sequential). -/
abbrev lessorLvl : Nat := 0


/-- **The lessor's reader pool** (persistent; the lease-src plan, 2026-11-02): a thread pool of
reader slots of the lessor of `γl` (`lessorRdOf`), at level `lessorLvl` (0), any of which a
goroutine borrows with its level-0 token for one lessor call (`Lookup`, `Leases`) and gives back after (`lessorRdPool_borrow`). The
server makes it of `NewLessor`'s slots it does not keep (`NewServer`). (lease-timing, 2026-12-08) Under
the name the lessor's reader-side names pin (`lrnPool`), so that a lease's expiry pool takes its loans
(`leaseExpPool`). -/
def lessorRdPool (γl : GName) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗
    inv lessorPoolN (lessorPoolBody (lrnPool γr) (lrnStock γr) (lessorRdOf γl)) ∗
    dghostVar (lrnStock γr) DFrac.discard true)

instance lessorRdPool_persistent (γl : GName) : Persistent (lessorRdPool (GF := GF) γl) := by
  unfold lessorRdPool; infer_instance

/-- **The lessor's reader pool, not stocked yet** (exclusive; lease-timing, 2026-12-08): the pool's
invariant, made by `NewLessor`, and the half of its stock flag at `false` the invariant does not hold.
`NewLessor` gives it with the slots; `lessorRdPool_init` stocks the pool with them. -/
def lessorPoolAuth (γl : GName) : IProp GF :=
  iprop(∃ γr : LessorRdNames, lessorPinR γl γr ∗
    inv lessorPoolN (lessorPoolBody (lrnPool γr) (lrnStock γr) (lessorRdOf γl)) ∗
    dghostVar (lrnStock γr) (DFrac.own (1 : Qp).half) false)

/-- **A loan of the lessor's reader pool** (lease-timing, 2026-12-08): what a borrower holds for the
slot it borrowed with its level-0 token (`lessorRdPool_borrowLoan`), until it gives the slot back
(`lessorRdPool_giveBackLoan`). It also borrows from a lease's expiry pool (`leaseExp_borrow`):
`lessor.Expired`'s thread, whose level-0 token is the lessor pool's. -/
def lessorLoan (γl : GName) : IProp GF :=
  iprop(lessorRdPool γl ∗ ∃ γr : LessorRdNames, lessorPinR γl γr ∗ threadPool.ownThreadLoan (lrnPool γr))

/-- **A right to one of a lease's expiry slots** (lease-timing, 2026-12-08): the level-0 token, or a loan
of the lessor's reader pool (`lessor.Expired`, inside its read lock). `Remaining` and `expired` take
either and give it back. -/
abbrev leaseSlotRight (γl : GName) (T : IProp GF) : Prop :=
  T = levelTok leaseLvl ∨ T = lessorLoan γl

/-- **The lease owner's resource** at the txn layer: its half of the live set and a reader slot
of the lessor's lock (`Lookup`); (unit T3) its revokers. -/
def lessorUserW (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) : IProp GF :=
  iprop(leaseOwnW γl L I w ∗ lessorRdOf γl ∗ leaseRevokers γl L)

/-- The txn layer's owner resource with no window open (auth-lease S4 item 7b). -/
abbrev lessorUser (γl : GName) (L : List w64) (I : GMap LeaseItem w64) : IProp GF :=
  lessorUserW γl L I none

/-- **The owner's resource opened at the live lease `l` of `id`** (the lease-keys plan, item 1,
2026-10-31): the item map's cost fact (`itemCostLt`, which `leaseClosers` keeps; C′, in place of its keys short), the lease `l`
(`isLeaseObj`), the owner's half of its item set (what `I` attaches to `id`) and a reader slot of
its lock, which `Keys()` takes, and the wand that closes the owner's resource back. `Lookup(id)`
by the owner gives it. Not persistent: a revoked lease keeps its `ID`
and `id` can be granted again, so "`l` is the lease of `id`" holds only of the owner's closers
at the time. -/
def leaseOwnOpenW (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64) (l : Loc)
    (w : Option LWin) : IProp GF :=
  iprop(⌜itemCostLt (receiptBound GF) I⌝ ∗ isLeaseObj γl l ∗ leaseItemsOwn l I id ∗
    sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l) ∗
    (leaseItemsOwn l I id ∗ sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l) -∗ leaseOwnW γl L I w))

/-- The owner's resource opened at a lease, with no window open (auth-lease S4 item 7b). -/
abbrev leaseOwnOpen (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64) (l : Loc) :
    IProp GF :=
  leaseOwnOpenW γl L I id l none

/-- **The txn layer's owner resource after `Lookup(id)` returned `l`**: `nil` and the resource as
it was, or the reader slot, the revokers and the owner's resource opened at `l`. -/
def lessorUserOpenW (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64) (l : Loc)
    (w : Option LWin) : IProp GF :=
  iprop((⌜l = null⌝ ∗ lessorUserW γl L I w) ∨
    (lessorRdOf γl ∗ leaseRevokers γl L ∗ leaseOwnOpenW γl L I id l w))

/-- The txn layer's owner resource after `Lookup`, with no window open (auth-lease S4 item 7b). -/
abbrev lessorUserOpen (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64) (l : Loc) :
    IProp GF :=
  lessorUserOpenW γl L I id l none

/-- **The owner holds a lower bound of the history** (its index `0`: the history is never
empty). -/
theorem leaseOwnW_lb (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) :
    leaseOwnW (GF := GF) γl L I w ⊢ leaseOwnW γl L I w ∗ lessorLb γl 0 := by
  unfold leaseOwnW leaseClosers
  iintro ⟨Hf, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcs, %γr, %hs, %Sm, #Hpr,
    Ha, %Hlast, HSm, HW⟩
  ihave #Hlb := monoListLbOwn_get γr.1 _ hs $$ Ha
  isplitl [Hf Him HI Hcs Ha HSm HW]
  · iframe Hf
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcs
    isplitr; · ipureintro; exact HC
    isplitr; · ipureintro; exact HIL
    isplitr; · ipureintro; exact HIS
    iexists γr, hs, Sm; iframe Hpr Ha HSm HW; ipureintro; exact Hlast
  iunfold lessorLb
  iexists γr, hs; iframe Hpr Hlb
  ipureintro
  cases hs with
  | nil => simp at Hlast
  | cons _ _ => simp

theorem leaseOwn_lb (γl : GName) (L : List w64) (I : GMap LeaseItem w64) :
    leaseOwn (GF := GF) γl L I ⊢ leaseOwn γl L I ∗ lessorLb γl 0 :=
  leaseOwnW_lb γl L I none

/-! ### One spec for the owner and the readers (Part B, 2026-10-31)

`Lookup` and `Lease.Keys` are called by the lease owner (the apply thread) and by readers (the
server's API layer); each has one spec, which takes the caller's view: the owner's resource, or
nothing more than a reader's (Part A's `LeaseView` pattern). -/

/-- **The owner's view before `Lookup(id)`**: the owner's resource at `(L, I)`, or nothing (a
reader). -/
def lookupViewW (γl : GName) (w : Option LWin) : Option (List w64 × GMap LeaseItem w64) → IProp GF
  | none => iprop(True)
  | some (L, I) => leaseOwnW γl L I w

/-- The owner's view before `Lookup(id)`, with no window open (auth-lease S4 item 7b). -/
abbrev lookupView (γl : GName) (U : Option (List w64 × GMap LeaseItem w64)) : IProp GF :=
  lookupViewW γl none U

theorem lookupViewW_some (γl : GName) (w : Option LWin) (L : List w64) (I : GMap LeaseItem w64) :
    lookupViewW (GF := GF) γl w (some (L, I)) = leaseOwnW γl L I w := rfl
theorem lookupView_none (γl : GName) : lookupView (GF := GF) γl none = iprop(True) := rfl
theorem lookupView_some (γl : GName) (L : List w64) (I : GMap LeaseItem w64) :
    lookupView (GF := GF) γl (some (L, I)) = leaseOwn γl L I := rfl

/-- **The owner's view after `Lookup(id)` returned `l`**: `nil` exactly when `id` is not live, and
the owner's resource as it was or opened at `l` (`leaseOwnOpen`); nothing for a reader. -/
def lookupViewAfterW (γl : GName) (id : w64) (l : Loc) (w : Option LWin) :
    Option (List w64 × GMap LeaseItem w64) → IProp GF
  | none => iprop(True)
  | some (L, I) => iprop(⌜l = null ↔ id ∉ L⌝ ∗
      ((⌜l = null⌝ ∗ leaseOwnW γl L I w) ∨ leaseOwnOpenW γl L I id l w))

/-- The owner's view after `Lookup(id)`, with no window open (auth-lease S4 item 7b). -/
abbrev lookupViewAfter (γl : GName) (id : w64) (l : Loc) (U : Option (List w64 × GMap LeaseItem w64)) :
    IProp GF :=
  lookupViewAfterW γl id l none U

theorem lookupViewAfterW_none (γl : GName) (id : w64) (l : Loc) (w : Option LWin) :
    lookupViewAfterW (GF := GF) γl id l w none = iprop(True) := rfl
theorem lookupViewAfterW_some (γl : GName) (id : w64) (l : Loc) (w : Option LWin) (L : List w64)
    (I : GMap LeaseItem w64) :
    lookupViewAfterW (GF := GF) γl id l w (some (L, I)) =
      iprop(⌜l = null ↔ id ∉ L⌝ ∗ ((⌜l = null⌝ ∗ leaseOwnW γl L I w) ∨ leaseOwnOpenW γl L I id l w)) := rfl
theorem lookupViewAfter_none (γl : GName) (id : w64) (l : Loc) :
    lookupViewAfter (GF := GF) γl id l none = iprop(True) := rfl
theorem lookupViewAfter_some (γl : GName) (id : w64) (l : Loc) (L : List w64) (I : GMap LeaseItem w64) :
    lookupViewAfter (GF := GF) γl id l (some (L, I)) =
      iprop(⌜l = null ↔ id ∉ L⌝ ∗ ((⌜l = null⌝ ∗ leaseOwn γl L I) ∨ leaseOwnOpen γl L I id l)) := rfl

/-- **Who calls `l.Keys()`**: the owner, at its item map `I`; or a reader with a lower bound `m` of
the history. -/
inductive KeysBy where
  | owner (I : GMap LeaseItem w64)
  | reader (m : Nat)

/-- **What `l.Keys()` of the lease `l` of `id` takes**: the owner's half of the item set and a
reader slot of `l.mu`; or, for a reader, `l` the lease of `id` at an index no earlier than `m`, and the
level-0 token of `l`'s leveled pool (`levelTok leaseLvl`), with which it borrows a slot from it (at
most `2^30 - 1` live threads). -/
def keysPre (γl : GName) (l : Loc) (id : w64) : KeysBy → IProp GF
  | .owner I => iprop(leaseItemsOwn l I id ∗ sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l))
  | .reader m => iprop(leaseLiveFrom γl m id l ∗ levelTok leaseLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝)

/-- **What `l.Keys()` returned `ks` says**: for the owner, exactly the keys `I` attaches to `id`;
for a reader, the keys of `l` at an index no earlier than `m` (`leaseKeysFrom`). -/
def keysPost (γl : GName) (l : Loc) (id : w64) (ks : List GoString) : KeysBy → IProp GF
  | .owner I => iprop(⌜∀ k : GoString, k ∈ ks ↔ I.lookup (LeaseItem.mk k) = some id⌝)
  | .reader m => leaseKeysFrom γl m id l ks

theorem keysPre_owner (γl : GName) (l : Loc) (id : w64) (I : GMap LeaseItem w64) :
    keysPre (GF := GF) γl l id (.owner I) =
      iprop(leaseItemsOwn l I id ∗ sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l)) := rfl
theorem keysPre_reader (γl : GName) (l : Loc) (id : w64) (m : Nat) :
    keysPre (GF := GF) γl l id (.reader m) =
      iprop(leaseLiveFrom γl m id l ∗ levelTok leaseLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝) := rfl
theorem keysPost_owner (γl : GName) (l : Loc) (id : w64) (ks : List GoString) (I : GMap LeaseItem w64) :
    keysPost (GF := GF) γl l id ks (.owner I) =
      iprop(⌜∀ k : GoString, k ∈ ks ↔ I.lookup (LeaseItem.mk k) = some id⌝) := rfl
theorem keysPost_reader (γl : GName) (l : Loc) (id : w64) (ks : List GoString) (m : Nat) :
    keysPost (GF := GF) γl l id ks (.reader m) = leaseKeysFrom γl m id l ks := rfl

/-- Two pins of one ghost map agree. -/
theorem lessorPin_agree (γl : GName) (lp lp' : Loc) :
    lessorPin (GF := GF) γl lp ∗ lessorPin γl lp' ⊢ ⌜lp = lp'⌝ := by
  unfold lessorPin lessorPinG lessorPinAll
  iintro ⟨⟨%γ1, %γ1', %γr1, H1⟩, ⟨%γ2, %γ2', %γr2, H2⟩⟩
  icombine H1 H2 gives %H
  ipureintro
  have h2 := H.2
  cases h2; rfl

/-- Two pins of one ghost map agree on all their names. -/
theorem lessorPinG_agree (γl : GName) (lp lp' : Loc) (γga γga' γcl γcl' : GName) :
    lessorPinG (GF := GF) γl lp γga γcl ∗ lessorPinG γl lp' γga' γcl' ⊢
      ⌜lp = lp' ∧ γga = γga' ∧ γcl = γcl'⌝ := by
  unfold lessorPinG lessorPinAll
  iintro ⟨⟨%γr1, H1⟩, ⟨%γr2, H2⟩⟩
  icombine H1 H2 gives %H
  ipureintro
  have h2 := H.2
  cases h2; exact ⟨rfl, rfl, rfl⟩

omit package_sem in
/-- Two pins of one ghost map agree on the reader-side names. -/
theorem lessorPinR_agree (γl : GName) (γr γr' : LessorRdNames) :
    lessorPinR (GF := GF) γl γr ∗ lessorPinR γl γr' ⊢ ⌜γr = γr'⌝ := by
  unfold lessorPinR lessorPinAll
  iintro ⟨⟨%lp1, %γa1, %γc1, H1⟩, ⟨%lp2, %γa2, %γc2, H2⟩⟩
  icombine H1 H2 gives %H
  ipureintro
  have h2 := H.2
  cases h2; rfl

omit package_sem in
/-- The lessor's time names are unique. -/
theorem lessorPinT_agree (γl : GName) (γt γt' : LessorTimeNames) :
    lessorPinT (GF := GF) γl γt ∗ lessorPinT γl γt' ⊢ ⌜γt = γt'⌝ := by
  unfold lessorPinT
  iintro ⟨⟨%γr, #H1, %E1⟩, ⟨%γr', #H2, %E2⟩⟩
  ihave %E := lessorPinR_agree γl γr γr' $$ [$H1 $H2]
  ipureintro; subst E; rw [← E1, ← E2]

/-- (LT A4, the keepers: `Attach`, `Detach`) **The lock's anchors over a snapshot with the last one's domain**
(`ltOk_snoc_same`). -/
theorem lessorLtMu_snoc_same (γl : GName) (q : Qp) {hs : List LSnap} {τ σ : LSnap}
    (hlast : hs.getLast? = some τ) (hdom : ∀ id : w64, (σ.1.lookup id).isSome ↔ (τ.1.lookup id).isSome) :
    lessorLtMu (GF := GF) γl q hs ⊢ lessorLtMu γl q (hs ++ [σ]) := by
  unfold lessorLtMu
  iintro ⟨%γt, %ans, #Hp, Ha, %Hok, #Hc⟩
  iexists γt, ans; iframe Hp Ha Hc; ipureintro; exact ltOk_snoc_same Hok hlast hdom

/-- (LT) **The lock's anchors and the apply thread's agree.** -/
theorem lessorLtMu_ltOwn_agree (γl : GName) (q : Qp) (hs : List LSnap) (ans : List LtAnc) :
    lessorLtMu (GF := GF) γl q hs ∗ ltOwn γl ans ⊢
      lessorLtMu γl q hs ∗ ltOwn γl ans ∗ ⌜ltOk hs ans⌝ := by
  unfold lessorLtMu ltOwn
  iintro ⟨⟨%γt, %ans0, #Hp, Ha, %Hok, #Hc⟩, ⟨%γt', #Hp', Ho, %Hpw, #Hc'⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %Hag := monoListAuthOwn_agree γt.an _ _ ans0 ans $$ Ha Ho
  obtain ⟨-, rfl⟩ := Hag
  isplitl [Ha]
  · iexists γt, ans0; iframe Hp Ha Hc; ipureintro; exact Hok
  isplitl [Ho]
  · iexists γt; iframe Hp Ho Hc'; ipureintro; exact Hpw
  ipureintro; exact Hok

/-- (LT A5–A7, the domain-changing appenders: `Grant`, `Revoke`, `Recover`) **A new snapshot with a new anchor**: with
the apply thread's half and a certificate at `(a, D)`, the snapshot `σ` of domain `D` appended to the history gets
the anchor `(|hs|, a, D)`, `a` above the last anchor's index (`ltOk_snoc_new`; the lock's half at `1`). -/
theorem lessorLtMu_snoc_new (γl : GName) (E : CoPset) {hs : List LSnap} {ans : List LtAnc} {σ : LSnap} {a : Nat}
    {D : List w64} (ha : ∀ x, ans.getLast? = some x → x.2.1 < a)
    (hdom : ∀ id : w64, (σ.1.lookup id).isSome ↔ id ∈ D) :
    lessorLtMu (GF := GF) γl 1 hs ∗ ltOwn γl ans ∗ ltCertAt γl (a, D) ⊢
      |={E}=> lessorLtMu γl 1 (hs ++ [σ]) ∗ ltOwn γl (ans ++ [(hs.length, a, D)]) := by
  unfold lessorLtMu ltOwn
  have hfr : ∀ (γ : GName) (l : List LtAnc), (monoListAuthOwn γ 1 l : IProp GF) ⊣⊢
      monoListAuthOwn γ (1 : Qp).half l ∗ monoListAuthOwn γ (1 : Qp).half l := fun γ l => by
    have := (monoListAuthOwn_fractional (GF := GF) γ l).fractional (1 : Qp).half (1 : Qp).half
    rwa [Qp.half_add_half] at this
  iintro ⟨⟨%γt, %ans0, #Hp, Ha, %Hok, #Hc⟩, ⟨%γt', #Hp', Ho, -, -⟩, #Hcert⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %Hag := monoListAuthOwn_agree γt.an _ _ ans0 ans $$ Ha Ho
  obtain ⟨-, rfl⟩ := Hag
  ihave Hfull := (hfr γt.an ans0).2 $$ [$Ha $Ho]
  imod monoListAuthOwn_update_app [(hs.length, a, D)] $$ Hfull with ⟨Hfull, -⟩
  icases (hfr γt.an _).1 $$ Hfull with ⟨Ha, Ho⟩
  imodintro
  have hok' := ltOk_snoc_new Hok ha hdom
  isplitl [Ha]
  · iexists γt, ans0 ++ [(hs.length, a, D)]; iframe Hp Ha
    isplitr
    · ipureintro; exact hok'
    iapply BigSepL.bigSepL_snoc.2
    iframe Hc
    iunfold ltCert; iexact Hcert
  · iexists γt; iframe Hp Ho
    isplitr
    · ipureintro; exact hok'.2.1
    iapply BigSepL.bigSepL_snoc.2
    iframe Hc
    iunfold ltCert; iexact Hcert

omit package_sem in
/-- (B9, option (a)) **The apply thread's anchors: their lower bound, order and certificates** (`ltOwn` kept). -/
theorem ltOwn_facts (γl : GName) (ans : List LtAnc) :
    ltOwn (GF := GF) γl ans ⊢ ltOwn γl ans ∗ ltAncLb γl ans ∗
      ⌜ans.Pairwise (fun x y => x.1 < y.1 ∧ x.2.1 < y.2.1)⌝ ∗ [∗list] x ∈ ans, ltCert γl x := by
  have hk : ∀ (γ : GName) (q : Qp) (l : List LtAnc),
      monoListAuthOwn (GF := GF) γ q l ⊢ monoListAuthOwn γ q l ∗ monoListLbOwn γ l := fun γ q l => by
    unfold monoListAuthOwn monoListLbOwn
    have h := Iris.MonoList.auth_lb_op (DFrac.own q) (l.map encodeO)
    refine Iris.BI.BIBase.Entails.trans ?_ (own_op γ _ _).1
    rw [← h]
  unfold ltOwn ltAncLb
  iintro ⟨%γt, #Hp, Ho, %Hpw, #Hc⟩
  icases hk γt.an _ ans $$ Ho with ⟨Ho, #Hlb⟩
  isplitl [Ho]
  · iexists γt; iframe Hp Ho Hc; ipureintro; exact Hpw
  isplitr
  · iexists γt; iframe Hp Hlb
  isplitr
  · ipureintro; exact Hpw
  iexact Hc

omit package_sem in
/-- (B9) **A lower bound of the anchors is a prefix of the apply thread's.** -/
theorem ltOwn_lb_prefix (γl : GName) (ans ans0 : List LtAnc) :
    ltOwn (GF := GF) γl ans ∗ ltAncLb γl ans0 ⊢ ltOwn γl ans ∗ ⌜ans0 <+: ans⌝ := by
  unfold ltOwn ltAncLb
  iintro ⟨⟨%γt, #Hp, Ho, %Hpw, #Hc⟩, ⟨%γt', #Hp', #Hlb⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %Hv := mono_list_auth_lb_valid γt.an _ ans ans0 $$ Ho Hlb
  isplitl [Ho]
  · iexists γt; iframe Hp Ho Hc; ipureintro; exact Hpw
  ipureintro; exact Hv.2

omit package_sem in
/-- (B9) **The last anchor of an extension is the old last or above it** (the anchors' order). -/
theorem ltLast_ord {ansm ans : List LtAnc} {xm x : LtAnc}
    (hpre : ansm <+: ans) (hm : ansm.getLast? = some xm) (hl : ans.getLast? = some x)
    (hpw : ans.Pairwise (fun x y => x.1 < y.1 ∧ x.2.1 < y.2.1)) : xm = x ∨ xm.2.1 < x.2.1 := by
  obtain ⟨r, rfl⟩ := hpre
  cases hr : r.reverse with
  | nil =>
    left
    have : r = [] := List.reverse_eq_nil_iff.1 hr
    subst this
    rw [List.append_nil, hm] at hl; exact Option.some.inj hl
  | cons y rs =>
    right
    have hr' : r = rs.reverse ++ [y] := by
      rw [← List.reverse_reverse r, hr]; simp
    subst hr'
    have hy : y = x := by
      rw [← List.append_assoc, List.getLast?_concat] at hl; exact Option.some.inj hl
    subst hy
    have hxm : xm ∈ ansm := by
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hm; simp
    exact ((List.pairwise_append.1 hpw).2.2 xm hxm y (by simp)).2

/-- (#90 keepAliveOnce R (2)) **A lease out of the lessor's map, anchored** (persistent; `lessor.Renew`'s not-found
evidence, ledger Session 34): a lower bound `ans` of the lessor `γl`'s anchors extending `ans0`, its last anchor `x`
with its certificate, and `id` out of `x`'s domain (the map's when it was read, `ltOk_last_dom`); (ledger Session 41)
the anchors' order (`ltOk`'s), so that `ans0`'s last anchor is at or below `x` (`ltLast_ord`). -/
def ltGone (γl : GName) (ans0 : List LtAnc) (id : w64) : IProp GF :=
  iprop(∃ (ans : List LtAnc) (x : LtAnc), ltAncLb γl ans ∗ ltCert γl x ∗
    ⌜ans0 <+: ans ∧ ans.getLast? = some x ∧ id ∉ x.2.2 ∧
      ans.Pairwise (fun x y => x.1 < y.1 ∧ x.2.1 < y.2.1)⌝)

instance ltGone_persistent (γl : GName) (ans0 : List LtAnc) (id : w64) :
    Persistent (ltGone (GF := GF) γl ans0 id) := by
  unfold ltGone; infer_instance

/-- (#90 keepAliveOnce R (2)) **The lock's anchors give a missing lease's evidence**: at the lock's history `hs` whose
last snapshot's map lacks `id`, and a lower bound `ans0` of the anchors (or none), `ltGone` (the anchors kept). -/
theorem lessorLtMu_gone (γl : GName) (q : Qp) (hs : List LSnap) (ans0 : List LtAnc) (id : w64) {σ : LSnap}
    (hσ : hs.getLast? = some σ) (hid : σ.1.lookup id = none) :
    lessorLtMu (GF := GF) γl q hs ∗ (⌜ans0 = []⌝ ∨ ltAncLb γl ans0) ⊢
      lessorLtMu γl q hs ∗ ltGone γl ans0 id := by
  have hk : ∀ (γ : GName) (q : Qp) (l : List LtAnc),
      monoListAuthOwn (GF := GF) γ q l ⊢ monoListAuthOwn γ q l ∗ monoListLbOwn γ l := fun γ q l => by
    unfold monoListAuthOwn monoListLbOwn
    have h := Iris.MonoList.auth_lb_op (DFrac.own q) (l.map encodeO)
    refine Iris.BI.BIBase.Entails.trans ?_ (own_op γ _ _).1
    rw [← h]
  unfold lessorLtMu ltGone ltAncLb
  iintro ⟨⟨%γt, %ans, #Hp, Ha, %Hok, #Hc⟩, H0⟩
  obtain ⟨x, hx⟩ : ∃ x, ans.getLast? = some x := by
    cases h : ans.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) Hok.1
    | some x => exact ⟨x, rfl⟩
  have hdom := ltOk_last_dom Hok hσ hx id
  have hxin : x ∈ ans := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hx
    rw [hys]; simp
  have hout : id ∉ x.2.2 := fun h => by
    have h2 := hdom.2 h
    rw [hid] at h2
    simp at h2
  ihave #Hcx : ltCert γl x $$ []
  · iapply (BigSepL.bigSepL_mem (PROP := IProp GF) hxin) $$ Hc
  icases hk γt.an _ ans $$ Ha with ⟨Ha, #Hlb⟩
  icases H0 with (%H0 | ⟨%γt', #Hp', #Hlb0⟩)
  · subst H0
    isplitl [Ha]
    · iexists γt, ans; iframe Hp Ha Hc; ipureintro; exact Hok
    iexists ans, x
    isplitr
    · iexists γt; iframe Hp Hlb
    iframe Hcx
    ipureintro; exact ⟨List.nil_prefix, hx, hout, Hok.2.1⟩
  · ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
    subst E
    ihave %Hv := mono_list_auth_lb_valid γt.an _ ans ans0 $$ Ha Hlb0
    isplitl [Ha]
    · iexists γt, ans; iframe Hp Ha Hc; ipureintro; exact Hok
    iexists ans, x
    isplitr
    · iexists γt; iframe Hp Hlb
    iframe Hcx
    ipureintro; exact ⟨Hv.2, hx, hout, Hok.2.1⟩

/-- (#90 keepAliveOnce R (2), ledger Session 35) **`lessorMu`'s history at a map without `id` gives `ltGone`**
(`lessorLtMu_gone` at its last snapshot `(M, I, T)`), the history kept: `Renew`'s two lookups that miss. -/
theorem lessorHist_gone (γl : GName) (q : Qp) (M : GMap w64 Loc) (I : GMap LeaseItem w64) (ans0 : List LtAnc)
    (id : w64) (hid : M.lookup id = none) :
    (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR (GF := GF) γl γr ∗
        monoListAuthOwn γr.1 q.half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝ ∗ lessorLtMu γl q hs) ∗
      (⌜ans0 = []⌝ ∨ ltAncLb γl ans0) ⊢
    (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗
        monoListAuthOwn γr.1 q.half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝ ∗ lessorLtMu γl q hs) ∗
      ltGone γl ans0 id := by
  iintro ⟨⟨%γr, %hs, Hpr, Hh, %hT, Hlt⟩, Ha⟩
  obtain ⟨T, hT⟩ := hT
  icases lessorLtMu_gone γl q hs ans0 id (σ := (M, I, T)) hT hid $$ [$Hlt $Ha] with ⟨Hlt, #Hg⟩
  iframe Hg
  iexists γr, hs
  iframe Hpr Hh Hlt
  ipureintro; exact ⟨T, hT⟩

/-- (#90 keepAliveOnce R (2), ledger Session 35) **An anchor appended after `xa` without `id` gives `revokec`'s
payload** (`Revoke`, after `lessorLtMu_snoc_new`): `id` in the old last anchor's domain and not in the new one's. -/
theorem ltOwn_revAnc (γl : GName) (ans : List LtAnc) (xa xn : LtAnc) (id : w64)
    (hxa : ans.getLast? = some xa) (hin : id ∈ xa.2.2) (hout : id ∉ xn.2.2) :
    ltOwn (GF := GF) γl (ans ++ [xn]) ⊢ ltOwn γl (ans ++ [xn]) ∗ ltRevAnc γl id := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hxa
  iintro Ho
  icases ltOwn_facts γl _ $$ Ho with ⟨Ho, #Hlb, %hpw, #Hc⟩
  iframe Ho
  have hord : xa.2.1 < xn.2.1 :=
    ((List.pairwise_append.1 hpw).2.2 xa (by simp) xn (by simp)).2
  ihave #Hca : ltCert γl xa $$ []
  · iapply (BigSepL.bigSepL_mem (PROP := IProp GF) (by simp : xa ∈ ys ++ [xa] ++ [xn])) $$ Hc
  ihave #Hcn : ltCert γl xn $$ []
  · iapply (BigSepL.bigSepL_mem (PROP := IProp GF) (by simp : xn ∈ ys ++ [xa] ++ [xn])) $$ Hc
  have he : ys ++ [xa] ++ [xn] = ys ++ [xa, xn] := by simp
  iunfold ltRevAnc
  iexists ys, xa, xn
  isplitr
  · rw [← he]; iexact Hlb
  iframe Hca Hcn
  ipureintro; exact ⟨hin, hout, hord⟩

/-- (nx) **The bit `lessorNx` names is the pinned time names'**. -/
theorem lessorNx_pinT (γl : GName) (γt : LessorTimeNames) (b : Bool) :
    lessorPinT (GF := GF) γl γt ∗ lessorNx γl b ⊢ ⌜γt.nx = b⌝ := by
  unfold lessorNx
  iintro ⟨#Hp, %γt', #Hp', %Hb⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  ipureintro; subst E; exact Hb

/-- (#90 lease-timing, D1a P3a2a) **The bit `lessorCap` names is the pinned time names'**. -/
theorem lessorCap_pinT (γl : GName) (γt : LessorTimeNames) (b : Bool) :
    lessorPinT (GF := GF) γl γt ∗ lessorCap γl b ⊢ ⌜γt.cap = b⌝ := by
  unfold lessorCap
  iintro ⟨#Hp, %γt', #Hp', %Hb⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  ipureintro; subst E; exact Hb

/-- (nx) **Two readings of the lessor's no-expiry bit agree**. -/
theorem lessorNx_agree (γl : GName) (a b : Bool) :
    lessorNx (GF := GF) γl a ∗ lessorNx γl b ⊢ ⌜a = b⌝ := by
  iintro ⟨#Ha, #Hb⟩
  iunfold lessorNx at Ha
  icases Ha with ⟨%γt, #Hp, %ha⟩
  ihave %hb := lessorNx_pinT γl γt b $$ [$Hp $Hb]
  ipureintro; rw [← ha, hb]

/-- (nx) **The lessor's read invariant reads its no-expiry bit** (the pinned time names'). -/
theorem lessorRdInv_nx (γl : GName) : lessorRdInv (GF := GF) γl ⊢ ∃ b : Bool, lessorNx γl b := by
  unfold lessorRdInv lessorNx lessorPinT
  iintro ⟨%γr, #Hp, -, -, -⟩
  iexists (lrnTime γr).nx, lrnTime γr
  isplitl []
  · iexists γr; iframe Hp; ipureintro; rfl
  · ipureintro; rfl

/-- (#90 pg53, S8c) **A TTL record from the pin**: what the pin `Wt` holds of `(γl, id, t)` is a record. -/
theorem ttlRec_of_pin (γl : GName) (Wt : GName → w64 → Int → IProp GF) (id : w64) (t : Int) :
    lessorTtlPin (GF := GF) γl Wt ∗ □ Wt γl id t ⊢ ttlRec γl id t := by
  iintro ⟨#Hp, #HW⟩
  iunfold lessorTtlPin at Hp
  icases Hp with ⟨%γt, #HpT, #Hs⟩
  iunfold ttlRec
  iexists γt, (fun a : GName × w64 × Int => Wt a.1 a.2.1 a.2.2)
  iframe HpT Hs
  iexact HW

/-- (#90 pg53, S8c) **A TTL record meets the pin**, after a step (the saved predicates agree under a later). -/
theorem ttlRec_pin (γl : GName) (Wt : GName → w64 → Int → IProp GF) (id : w64) (t : Int) :
    lessorTtlPin (GF := GF) γl Wt ∗ ttlRec γl id t ⊢ ▷ □ Wt γl id t := by
  iintro ⟨#Hp, #Hr⟩
  iunfold lessorTtlPin at Hp
  iunfold ttlRec at Hr
  icases Hp with ⟨%γt, #HpT, #Hs⟩
  icases Hr with ⟨%γt', %Φ, #HpT', #Hs', #HΦ⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$HpT $HpT']
  subst E
  ihave #Hag := saved_pred_agree γt.wt DFrac.discard DFrac.discard Φ
    (fun a : GName × w64 × Int => Wt a.1 a.2.1 a.2.2) (γl, id, t) $$ Hs' Hs
  inext
  ihave #Hiff := internalEq_iff _ _ $$ Hag
  iintro !>
  icases Hiff with ⟨Hto, -⟩
  iapply Hto $$ HΦ

/-- (#90 lease timing, the TTL tie, ledger Session 61) **A TTL record in a no-expiry deployment is the cap**: if the
lessor's TTL pin `Wt` holds only of `MaxLeaseTTL` (`946080000`) when `nx` (the pin's law; the server's `srvWlt` at
`nx := nxOf γk.lm γk.au`), a TTL record of `γl` is `946080000`, after a step (`ttlRec_pin`). -/
theorem ttlRec_nx (γl : GName) (Wt : GName → w64 → Int → IProp GF) (nx : Bool) (id : w64) (t : Int) :
    lessorTtlPin (GF := GF) γl Wt ∗ □ (∀ (id' : w64) (t' : Int), Wt γl id' t' -∗ ⌜nx = true → t' = 946080000⌝) ∗
      ttlRec γl id t ⊢ ▷ ⌜nx = true → t = 946080000⌝ := by
  iintro ⟨#Hp, #Hlaw, #Hr⟩
  ihave #HW := ttlRec_pin γl Wt id t $$ [$Hp $Hr]
  inext
  ispecialize Hlaw $$ %id %t HW
  iexact Hlaw

/-- (#90 lease timing, the TTL tie, ledger Session 61) **Every entry of a lease's expiry history has the cap as its TTL
in a no-expiry deployment**: an entry `x` of a history the time invariant keeps (`xhistOk`, whose entries carry their
`ttlRec`), under the pin's law as `ttlRec_nx`'s: `x.t = 946080000` when `nx`, after a step. What `Lease.Remaining`'s
caller, holding an entry's anchor `x.a` through the lessor's time invariant, reads for `Remaining_pos`'s
`⌜t = 946080000⌝`. -/
theorem xhistOk_ttl_nx (γl : GName) (Wt : GName → w64 → Int → IProp GF) (nx : Bool) (id : w64) (h : List XEntry)
    (Es : GMap Nat (Rat × Int × Int)) (i : Nat) (x : XEntry) (hx : h[i]? = some x) :
    lessorTtlPin (GF := GF) γl Wt ∗ □ (∀ (id' : w64) (t' : Int), Wt γl id' t' -∗ ⌜nx = true → t' = 946080000⌝) ∗
      xhistOk γl id h Es ⊢ ▷ ⌜nx = true → x.t = 946080000⌝ := by
  iintro ⟨#Hp, #Hlaw, Hh⟩
  iunfold xhistOk at Hh
  icases Hh with ⟨-, Hl, -⟩
  ihave ⟨-, -, -, #Hr⟩ := BigSepL.bigSepL_lookup (Φ := fun _ y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
    xPayload (GF := GF) γl id y ∗ ttlRec (GF := GF) γl id y.t)) hx $$ Hl
  iapply ttlRec_nx γl Wt nx id x.t
  iframe Hp Hlaw Hr

/-- (#90 pg86, W4) **A start record from the pin**: what the pin `Ws` holds of `(γl, ε)` is a record. -/
theorem lessorWs_of_pin (γl : GName) (Ws : GName → Nat → IProp GF) (ε : Nat) :
    lessorStartPin (GF := GF) γl Ws ∗ □ Ws γl ε ⊢ lessorWs γl ε := by
  iintro ⟨#Hp, #HW⟩
  iunfold lessorStartPin at Hp
  icases Hp with ⟨%γt, #HpT, #Hs⟩
  iunfold lessorWs
  iexists γt, (fun a : GName × Nat => Ws a.1 a.2)
  iframe HpT Hs
  iexact HW

/-- (#90 pg86, W4) **A start record meets the pin**, after a step (the saved predicates agree under a later). -/
theorem lessorWs_pin (γl : GName) (Ws : GName → Nat → IProp GF) (ε : Nat) :
    lessorStartPin (GF := GF) γl Ws ∗ lessorWs γl ε ⊢ ▷ □ Ws γl ε := by
  iintro ⟨#Hp, #Hr⟩
  iunfold lessorStartPin at Hp
  iunfold lessorWs at Hr
  icases Hp with ⟨%γt, #HpT, #Hs⟩
  icases Hr with ⟨%γt', %Φ, #HpT', #Hs', #HΦ⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$HpT $HpT']
  subst E
  ihave #Hag := saved_pred_agree γt.ws DFrac.discard DFrac.discard Φ
    (fun a : GName × Nat => Ws a.1 a.2) (γl, ε) $$ Hs' Hs
  inext
  ihave #Hiff := internalEq_iff _ _ $$ Hag
  iintro !>
  icases Hiff with ⟨Hto, -⟩
  iapply Hto $$ HΦ

/-- (#90 pg80, ledger pg78 (A); pg89 at `τ`) **A saved-predicate witness meets the pins**, after a step: what
`lessorWvAt γl k ids ε τ` says is the pinned predicates' (`wvPred W Wp Wg`) at `(k, γl, ids, ε, τ)`. -/
theorem lessorWvAt_pin (γl : GName) (W : GName → List w64 → Nat → IProp GF) (Wp : GName → w64 → Nat → IProp GF)
    (Wg : GName → w64 → Nat → Rat → IProp GF) (k : Nat) (ids : List w64) (ε : Nat) (τ : Rat) :
    lessorTimePins (GF := GF) γl W Wp Wg ∗ lessorWvAt γl k ids ε τ ⊢ ▷ □ wvPred W Wp Wg (k, γl, ids, ε, τ) := by
  iintro ⟨#Hp, #Hr⟩
  iunfold lessorTimePins at Hp
  iunfold lessorWvAt at Hr
  icases Hp with ⟨%γt, #HpT, #Hs⟩
  icases Hr with ⟨%γt', %Φ, #HpT', #Hs', -, #HΦ⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$HpT $HpT']
  subst E
  ihave #Hag := saved_pred_agree γt.wv DFrac.discard DFrac.discard Φ (wvPred W Wp Wg) (k, γl, ids, ε, τ) $$ Hs' Hs
  inext
  ihave #Hiff := internalEq_iff _ _ $$ Hag
  iintro !>
  icases Hiff with ⟨Hto, -⟩
  iapply Hto $$ HΦ

/-- (#90 pg80; pg89) `lessorWvAt_pin` at the witness's own `τ`. -/
theorem lessorWv_pin (γl : GName) (W : GName → List w64 → Nat → IProp GF) (Wp : GName → w64 → Nat → IProp GF)
    (Wg : GName → w64 → Nat → Rat → IProp GF) (k : Nat) (ids : List w64) (ε : Nat) :
    lessorTimePins (GF := GF) γl W Wp Wg ∗ lessorWv γl k ids ε ⊢
      ∃ τ : Rat, ▷ □ wvPred W Wp Wg (k, γl, ids, ε, τ) := by
  iintro ⟨#Hp, #Hr⟩
  iunfold lessorWv at Hr
  icases Hr with ⟨%τ, #Hr⟩
  iexists τ
  iapply lessorWvAt_pin γl W Wp Wg k ids ε τ $$ [$Hp $Hr]

/-- **Leases' records made** (milestone 2d): every lease of `M'` (its own state, `leaseMeta0`) gets its expiry
recorded in the map `X` (none of them there yet), which becomes `leaseMeta`. -/
theorem xe_record_all (γl : GName) (γt : LessorTimeNames) (M' : GMap w64 Loc) :
    ∀ X : GMap w64 (w64 × w64), (∀ id, (M'.lookup id).isSome → X.lookup id = none) →
      lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.xe 1 X ∗ ([∗map] id ↦ l ∈ M', leaseMeta0 γl id l 1) ⊢
      |==> ∃ X' : GMap w64 (w64 × w64), ghostMapAuth γt.xe 1 X' ∗
        ⌜∀ id, (X'.lookup id).isSome = ((X.lookup id).isSome || (M'.lookup id).isSome)⌝ ∗
        [∗map] id ↦ l ∈ M', leaseMeta γl id l 1 := by
  induction M' using GMap.map_ind with
  | h0 =>
    intro X _
    iintro ⟨-, HX, -⟩
    imodintro
    iexists X
    iframe HX
    isplitr
    · ipureintro; intro id; simp
    · iapply BigSepM.bigSepM_empty.2; itrivial
  | hins k v m hk ih =>
    intro X hX
    iintro ⟨#Hp, HX, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i x => leaseMeta0 (GF := GF) γl i x 1) hk).1 $$ Hm with ⟨Hv, Hm⟩
    have hX' : ∀ id, (m.lookup id).isSome → X.lookup id = none := fun id h => by
      apply hX id
      by_cases hki : k = id
      · subst hki; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hki]; exact h
    imod (ih X hX') $$ [HX Hm] with ⟨%X', HX, %HX', Hm⟩
    · iframe Hp HX Hm
    have hk' : X'.lookup k = none := by
      have h1 := HX' k
      have h2 : X.lookup k = none := hX k (by simp [GMap.lookup_insert])
      rw [h2, hk] at h1
      simpa using h1
    iunfold leaseMeta0 at Hv
    icases Hv with ⟨#HID, Ht, Hc, Hr, ⟨%oa, He, Ha⟩, #Hg⟩
    imod (ghost_map_insert (GF := GF) (γ := γt.xe) k (xv (zero_val _root_.Perennial.time.Time)) hk') $$ HX with ⟨HX, Hx⟩
    imodintro
    iexists X'.insert k (xv (zero_val _root_.Perennial.time.Time))
    iframe HX
    isplitr
    · ipureintro
      intro id
      by_cases hki : k = id
      · subst hki; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hki, GMap.lookup_insert_ne _ _ hki]; exact HX' id
    iapply (BigSepM.bigSepM_insert (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hk).2
    iframe Hm
    iunfold leaseMeta
    iframe HID Ht Hc Hr Hg
    iexists (zero_val _root_.Perennial.time.Time), oa
    iframe He Ha
    iunfold xexpFrag
    iexists γt; iframe Hp Hx

/-- **Leases' records dropped** (milestone 2d): the records of `M`'s leases leave the map. -/
theorem xe_unrecord_all (γl : GName) (γt : LessorTimeNames) (M : GMap w64 Loc) :
    ∀ X : GMap w64 (w64 × w64),
      lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.xe 1 X ∗ ([∗map] id ↦ l ∈ M, leaseMeta γl id l 1) ⊢
      |==> ∃ X' : GMap w64 (w64 × w64), ghostMapAuth γt.xe 1 X' ∗
        ⌜∀ id, (X'.lookup id).isSome = ((X.lookup id).isSome && !(M.lookup id).isSome)⌝ := by
  induction M using GMap.map_ind with
  | h0 =>
    intro X
    iintro ⟨-, HX, -⟩
    imodintro
    iexists X
    iframe HX
    ipureintro; intro id; simp
  | hins k v m hk ih =>
    intro X
    iintro ⟨#Hp, HX, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hk).1 $$ Hm with ⟨Hv, Hm⟩
    iunfold leaseMeta at Hv
    icases Hv with ⟨-, -, -, -, ⟨%e, %oa, -, -, Hx⟩, -⟩
    iunfold xexpFrag at Hx
    icases Hx with ⟨%γt', #Hp', Hx⟩
    ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
    subst E
    imod (ghost_map_delete (GF := GF) (γ := γt.xe)) $$ HX Hx with HX
    imod (ih (X.delete k)) $$ [HX Hm] with ⟨%X', HX, %HX'⟩
    · iframe Hp HX Hm
    imodintro
    iexists X'
    iframe HX
    ipureintro
    intro id
    rw [HX' id]
    by_cases hki : k = id
    · subst hki; simp [hk]
    · rw [GMap.lookup_delete_ne _ hki, GMap.lookup_insert_ne _ _ hki]

/-- **The `ttl` field of a lease found in the history is the lessor's TTL of its id there** (the
lease-expiry plan's R5, 2026-11-04): what a reader that looked a lease up and read its `ttl`
(`TimeToLive`'s `GrantedTTL`) learns of the history. -/
theorem leaseLiveFrom_ttl (γl : GName) (m : Nat) (id : w64) (l : Loc) (t : w64) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ leaseLiveFrom γl m id l ∗ lsF go!"ttl" l ↦□ t ⊢
      |={E}=> ∃ i : Nat, ⌜m ≤ i⌝ ∗ leaseTTLAt γl i id t := by
  unfold lessorRdInv leaseLiveFrom leaseTTLAt lessorAt
  iintro ⟨⟨%γr, #Hp, #Hinv, -⟩, #⟨%i, %σ, %Hi, %γr2, #Hp2, #Hidx⟩, #Ht⟩
  ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H2
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Ha, >HS, >%Hok, >%Hmono, HU, #Htie, Hids⟩
  ihave HtieH := ttlTies_heap γl hs $$ Htie
  icases HtieH with #>HtieH
  ihave %Hhs := mono_list_auth_idx_lookup γr.1 _ hs i σ $$ Ha Hidx
  ihave #Hσ := BigSepL.bigSepL_lookup (Φ := fun _ σ => ttlTieH (GF := GF) σ) Hhs $$ HtieH
  iunfold ttlTieH at Hσ
  icases Hσ with ⟨-, #Hm⟩
  ihave ⟨%t', %Ht', #Ht2⟩ := BigSepM.bigSepM_lookup (Φ := fun i x => (iprop(∃ t' : w64,
    ⌜σ.2.2.lookup i = some t'⌝ ∗ lsF go!"ttl" x ↦□ t') : IProp GF))
    (show Iris.Std.PartialMap.get? σ.1 id = some l from Hi.2) $$ Hm
  icombine Ht Ht2 gives %Heq
  subst Heq
  imod Hclose $$ [Ha HS HU Hids] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm; iframe Ha HS HU Htie Hids; ipureintro
    exact ⟨Hok, Hmono⟩
  imodintro
  iexists i
  isplitr
  · ipureintro; exact Hi.1
  iexists σ
  isplitr
  · ipureintro; exact Ht'
  iexists γr; iframe Hp Hidx

/-- **A lessor that has had no lease starts empty** (the lease-expiry plan's E3 (c), 2026-11-05):
with the ids it ever had none (`leaseEver γl []`), its history's first snapshot has no lease, no
item and no TTL (`histIn`, `ttlTie`). What `NewServer` mints right after `NewLessor`. -/
theorem lessorAt_empty (γl : GName) (E : CoPset) (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ leaseEver γl [] ⊢
      |={E}=> lessorAt γl 0 (∅, ∅, ∅) ∗ leaseEver γl [] := by
  unfold lessorRdInv leaseEver lessorAt
  iintro ⟨⟨%γr, #Hp, #Hinv, -⟩, ⟨%γr2, #Hp2, HUo⟩⟩
  ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H2
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, Hids⟩
  ihave HtieH := ttlTies_heap γl hs $$ Htie
  icases HtieH with #>HtieH
  icases HU with ⟨%U0, HU, %HUi⟩
  ihave %HUe := dghostVar_agree γr.2.2.2.1 _ _ _ _ $$ HUo HU
  subst HUe
  obtain ⟨σ, hσ⟩ : ∃ σ, hs[0]? = some σ := by
    cases hs with
    | nil => exact absurd rfl Hok.2.1
    | cons σ _ => exact ⟨σ, rfl⟩
  ihave #Hσ := BigSepL.bigSepL_lookup (Φ := fun _ σ => ttlTieH (GF := GF) σ) hσ $$ HtieH
  iunfold ttlTieH at Hσ
  icases Hσ with ⟨%Htt, -⟩
  have h1 : ∀ k, σ.1.lookup k = none := fun k => by
    cases h : σ.1.lookup k with
    | none => rfl
    | some _ => exact absurd (HUi.2.1 0 σ k hσ (Or.inl (by simp [h]))) List.not_mem_nil
  have h2 : ∀ it, σ.2.1.lookup it = none := fun it => by
    cases h : σ.2.1.lookup it with
    | none => rfl
    | some k => exact absurd (HUi.2.1 0 σ k hσ (Or.inr ⟨it, h⟩)) List.not_mem_nil
  have h3 : ∀ k, σ.2.2.lookup k = none := fun k => by
    cases h : σ.2.2.lookup k with
    | none => rfl
    | some _ =>
      have := (Htt k).1 (by simp [h])
      rw [h1 k] at this; cases this
  have hσe : σ = (∅, ∅, ∅) := by
    obtain ⟨a, b, c⟩ := σ
    simp only [Prod.mk.injEq]
    refine ⟨GMap.ext fun k => ?_, GMap.ext fun k => ?_, GMap.ext fun k => ?_⟩
    · rw [h1 k, GMap.lookup_empty]
    · rw [h2 k, GMap.lookup_empty]
    · rw [h3 k, GMap.lookup_empty]
  subst hσe
  ihave #Hlb := monoListLbOwn_get γr.1 _ hs $$ Ha
  ihave #Hidx := monoListIdxOwn_get 0 _ hσ $$ Hlb
  imod Hclose $$ [Ha HS HU Hids] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm; iframe Ha HS Htie Hids
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hmono
    iexists []; iframe HU; ipureintro; exact HUi
  imodintro
  isplitr
  · iexists γr; iframe Hp Hidx
  iexists γr; iframe Hp HUo

/-- **A `w64` field owned whole is not also read-only** (Perennial's
`typedPointsto_own_discard_false`). -/
theorem w64_own_discard_false (l : Loc) (v w : w64) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ∗ typedPointsto l w DFrac.discard ⊢ False :=
  typedPointsto_own_discard_false (by decide) l v w

/-- **A reader's item set is its lease's keys in the history** (Part B; `Keys()` from a reader):
the element `S` of the item sets' map of a lease `l` of `id` at an index `≥ m` is what the item map
attaches to `id` at an index `≥ m` where the lease map has `l` (the last one that has it: `setsOk`,
the same id there: `oneIdPerLease`), every key of it short. -/
theorem itemSet_keysFrom (γl : GName) (γr : LessorRdNames) (l : Loc) (dq : DFrac)
    (S : GMap LeaseItem Unit) (m : Nat) (id : w64) (E : CoPset) (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ leaseLiveFrom γl m id l ∗
      ghostMapElem γr.2.1 l dq S ⊢
    |={E}=> ghostMapElem γr.2.1 l dq S ∗ ∃ (i : Nat) (σ : LSnap),
      ⌜m ≤ i ∧ σ.1.lookup id = some l ∧ itemsFor σ.2.1 id S ∧ itemCostLt (receiptBound GF) σ.2.1⌝ ∗
      lessorAt γl i σ := by
  unfold lessorRdInv leaseLiveFrom lessorAt
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, #⟨%i, %σ, %Hi, %γr2, #Hp2, #Hidx⟩, He⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H1; subst H2
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Ha, >HS, >%Hok, >%Hmono, Hids⟩
  ihave %HSm := ghost_map_lookup $$ HS He
  ihave %Hhs := mono_list_auth_idx_lookup γr.1 _ hs i σ $$ Ha Hidx
  ihave #Hlb := monoListLbOwn_get γr.1 _ hs $$ Ha
  rcases Hok.1.2 l S HSm with ⟨Hnever, -⟩ | ⟨id', j, τ, Hlast, Hj, Hit⟩
  · exact absurd Hi.2 (Hnever i σ id Hhs)
  obtain ⟨⟨τ', Hj', Hτ'⟩, Hlater⟩ := Hlast
  rw [Hj] at Hj'
  cases Hj'
  have Hid : id = id' := Hok.2.2.1 i j σ τ id id' l Hhs Hj Hi.2 Hτ'
  subst Hid
  have Hij : i ≤ j := by
    refine Nat.le_of_not_lt fun hlt => ?_
    exact Hlater i σ hlt Hhs Hi.2
  have Hshort : itemCostLt (receiptBound GF) τ.2.1 := Hok.2.2.2 τ (List.mem_of_getElem? Hj)
  ihave #Hidx' := monoListIdxOwn_get j τ Hj $$ Hlb
  imod Hclose $$ [Ha HS Hids] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm; iframe Ha HS Hids; ipureintro; exact ⟨Hok, Hmono⟩
  imodintro
  iframe He
  iexists j, τ
  isplitr
  · ipureintro; exact ⟨Nat.le_trans Hi.1 Hij, Hτ', Hit, Hshort⟩
  iexists γr; iframe Hp Hidx'

/-- **The mode is the pinned names'.** -/
theorem lessorModeIs_pin (γl : GName) (b : Bool) (γr : LessorRdNames) :
    lessorModeIs (GF := GF) γl b ∗ lessorPinR γl γr ⊢ ⌜γr.2.2.1 = b⌝ := by
  unfold lessorModeIs
  iintro ⟨⟨%γr0, #Hp0, %Hb⟩, #Hp⟩
  ihave %H := lessorPinR_agree γl γr γr0 $$ [$Hp $Hp0]
  subst H; ipureintro; exact Hb

/-- **A lessor has one mode.** -/
theorem lessorModeIs_agree (γl : GName) (a b : Bool) :
    lessorModeIs (GF := GF) γl a ∗ lessorModeIs γl b ⊢ ⌜a = b⌝ := by
  iintro ⟨#Ha, #Hb⟩
  iunfold lessorModeIs at Hb
  icases Hb with ⟨%γr, #Hp, %Hb⟩
  ihave %Ha' := lessorModeIs_pin γl a γr $$ [$Ha $Hp]
  ipureintro; rw [← Ha', Hb]

/-- **A lease granted by the monotone lessor is listed by every later `Leases()`** (the lease-grant
plan's D2, 2026-11-02): the history's lease maps keep it (`histMono`). -/
theorem leaseGrantedAt_listed (γl : GName) (i j : Nat) (id : w64) (ids : List w64) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) (hij : i ≤ j) :
    lessorRdInv (GF := GF) γl ∗ leaseGrantedAt γl i id ∗ leaseIdsAt γl j ids ⊢
      |={E}=> ⌜id ∈ ids⌝ := by
  unfold lessorRdInv leaseGrantedAt leaseIdsAt lessorModeIs lessorAt
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, ⟨⟨%γr0, #Hp0, %Hm⟩, %σ, %Hσ, %γr2, #Hp2, #Hi⟩,
    ⟨%τ, %Hτ, %γr3, #Hp3, #Hj⟩⟩
  ihave %H0 := lessorPinR_agree γl γr1 γr0 $$ [$Hp1 $Hp0]
  ihave %H2 := lessorPinR_agree γl γr1 γr2 $$ [$Hp1 $Hp2]
  ihave %H3 := lessorPinR_agree γl γr1 γr3 $$ [$Hp1 $Hp3]
  subst H0; subst H2; subst H3
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Ha, >HS, >%Hok, >%Hmono, Hids⟩
  ihave %Hhi := mono_list_auth_idx_lookup γr1.1 _ hs i σ $$ Ha Hi
  ihave %Hhj := mono_list_auth_idx_lookup γr1.1 _ hs j τ $$ Ha Hj
  imod Hclose $$ [Ha HS Hids] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm; iframe Ha HS Hids; ipureintro; exact ⟨Hok, Hmono⟩
  imodintro
  ipureintro
  exact (Hτ.2 id).2 (Hmono Hm i j σ τ id hij Hhi Hhj Hσ)

/-- Two shares of the live set agree. -/
theorem leaseFrag_agree (γl : GName) (q1 q2 : Qp) (L1 L2 : List w64) :
    leaseFrag (GF := GF) γl q1 L1 ∗ leaseFrag γl q2 L2 ⊢ ⌜L1 = L2⌝ := by
  unfold leaseFrag
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  ipureintro
  have h2 := H.2
  cases h2; rfl

/-- (S5 step 5b of the promise ghost, #90, ledger 2026-12-10 pg7) **A share `q` of the lessor owner's live set `L`**
(`leaseFrag`; the owner's half is in `leaseOwnW`): what `lessor.Promote` takes to know that every lease it extends is
in `L`, so that it needs `Wp` only of `L`'s ids. -/
def leaseLiveList (γl : GName) (q : Qp) (L : List w64) : IProp GF := leaseFrag γl q L

/-- The owner's half of the live set is a share of it. -/
theorem leaseLiveList_frag (γl : GName) (q : Qp) (L : List w64) :
    leaseLiveList (GF := GF) γl q L ⊣⊢ leaseFrag γl q L := .rfl

/-- The share given to `Promote` agrees with the lessor's own (`lessorMu`'s); both kept. -/
theorem leaseLiveList_agree (γl : GName) (q1 q2 : Qp) (L1 L2 : List w64) :
    leaseLiveList (GF := GF) γl q1 L1 ∗ leaseFrag γl q2 L2 ⊢
      leaseLiveList γl q1 L1 ∗ leaseFrag γl q2 L2 ∗ ⌜L1 = L2⌝ := by
  unfold leaseLiveList leaseFrag
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  have h2 := H.2
  cases h2
  isplitl [H1]
  · iexact H1
  isplitl [H2]
  · iexact H2
  ipureintro; rfl

/-- The owner's resource, closed back from its opening at a lease. -/
theorem leaseOwnOpenW_close (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64)
    (l : Loc) (w : Option LWin) : leaseOwnOpenW (GF := GF) γl L I id l w ⊢ leaseOwnW γl L I w := by
  unfold leaseOwnOpenW
  iintro ⟨-, -, Hio, Hslot, Hback⟩
  iapply Hback; iframe

theorem leaseOwnOpen_close (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64)
    (l : Loc) : leaseOwnOpen (GF := GF) γl L I id l ⊢ leaseOwn γl L I :=
  leaseOwnOpenW_close γl L I id l none

/-- The txn layer's owner resource, closed back after `Lookup`. -/
theorem lessorUserOpenW_close (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64)
    (l : Loc) (w : Option LWin) : lessorUserOpenW (GF := GF) γl L I id l w ⊢ lessorUserW γl L I w := by
  unfold lessorUserOpenW
  iintro (⟨-, Hu⟩ | ⟨Hrd, Hrvk, Ho⟩)
  · iexact Hu
  · unfold lessorUserW
    iframe Hrd Hrvk
    iapply leaseOwnOpenW_close $$ Ho

theorem lessorUserOpen_close (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (id : w64)
    (l : Loc) : lessorUserOpen (GF := GF) γl L I id l ⊢ lessorUser γl L I :=
  lessorUserOpenW_close γl L I id l none

/-- **Every lease of the owner's item map is live** (the lease-keys plan, item 2): so a lease not
in `L` (a `nil` `Lookup`) holds no key. -/
theorem leaseOwnW_items_live (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) :
    leaseOwnW (GF := GF) γl L I w ⊢
      leaseOwnW γl L I w ∗ ⌜∀ (it : LeaseItem) (id : w64), I.lookup it = some id → id ∈ L⌝ := by
  unfold leaseOwnW leaseClosers
  iintro ⟨Hfr, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcm⟩
  isplitl
  · iframe Hfr
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcm
    ipureintro; exact ⟨HC, HIL, HIS⟩
  · ipureintro; exact HIL

theorem leaseOwn_items_live (γl : GName) (L : List w64) (I : GMap LeaseItem w64) :
    leaseOwn (GF := GF) γl L I ⊢
      leaseOwn γl L I ∗ ⌜∀ (it : LeaseItem) (id : w64), I.lookup it = some id → id ∈ L⌝ :=
  leaseOwnW_items_live γl L I none

/-- **Every key of the owner's item map is short** (Q4 (b)). -/
theorem leaseOwnW_items_short (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) :
    leaseOwnW (GF := GF) γl L I w ⊢ leaseOwnW γl L I w ∗ ⌜itemKeysShort I⌝ := by
  unfold leaseOwnW leaseClosers
  iintro ⟨Hfr, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcm⟩
  isplitl
  · iframe Hfr
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcm
    ipureintro; exact ⟨HC, HIL, HIS⟩
  · ipureintro; exact itemKeysShort_of_cost HIS

/-- **The owner's item map has the cost fact** (C′). -/
theorem leaseOwnW_items_cost (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) :
    leaseOwnW (GF := GF) γl L I w ⊢ leaseOwnW γl L I w ∗ ⌜itemCostLt (receiptBound GF) I⌝ := by
  unfold leaseOwnW leaseClosers
  iintro ⟨Hfr, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcm⟩
  isplitl
  · iframe Hfr
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcm
    ipureintro; exact ⟨HC, HIL, HIS⟩
  · ipureintro; exact HIS

/-- **The writer's receipt for its item map** (C′ step 2, #90, 2026-12-09): a persistent receipt `⧖A`
that pays the item map's cost (`itemCost I ≤ A`). The store's writer (`put`, restore) holds it beside
the owner's resource (`leaseOwnW`), from `⧖0` at the empty item map that `NewLessor` and `Recover`
give (`itemCostRcpt_empty`). Before `Attach`, a receipt `⧖A'` with `A + keysCost` of the new items'
keys `≤ A'` (which `string(key)` pays, from `⧖A` on: step 3) gives `Attach`'s premise
(`itemCostRcpt_attach_lt`) and the writer's new receipt (`itemCostRcpt_attach`); `Detach` keeps it
(`itemCostRcpt_detach`). -/
def itemCostRcpt (A : Nat) (I : GMap LeaseItem w64) : IProp GF :=
  iprop(⧖A ∗ ⌜itemCost I ≤ A⌝)

instance itemCostRcpt_persistent (A : Nat) (I : GMap LeaseItem w64) :
    Persistent (itemCostRcpt (GF := GF) A I) := by
  unfold itemCostRcpt; infer_instance

instance itemCostRcpt_timeless (A : Nat) (I : GMap LeaseItem w64) :
    Timeless (itemCostRcpt (GF := GF) A I) := by
  unfold itemCostRcpt; infer_instance

/-- The empty item map's receipt, at `⧖0` (`NewLessor`'s and `Recover`'s item map). -/
theorem itemCostRcpt_empty : ⊢ |==> itemCostRcpt (GF := GF) 0 (∅ : GMap LeaseItem w64) := by
  unfold itemCostRcpt
  imod preceipt_zero (GF := GF) with #H0
  imodintro
  isplitl []
  · iexact H0
  · ipureintro; rw [itemCost_empty]; exact Nat.le_refl 0

/-- The receipt bounds the item map's cost by the receipt bound. -/
theorem itemCostRcpt_lt (A : Nat) (I : GMap LeaseItem w64) :
    itemCostRcpt (GF := GF) A I ⊢ ⌜itemCost I < receiptBound GF⌝ := by
  unfold itemCostRcpt
  iintro ⟨#Hr, %Hc⟩
  ihave %Hlt := preceipt_lt (GF := GF) A $$ Hr
  ipureintro; omega

/-- **`Attach`'s premise from the writer's receipt** and a receipt `⧖A'` paying the new items' keys. -/
theorem itemCostRcpt_attach_lt (A A' : Nat) (I : GMap LeaseItem w64) (xs : List LeaseItem) (id : w64)
    (h : A + keysCost (xs.map (·.Key')) ≤ A') :
    itemCostRcpt (GF := GF) A I ∗ ⧖A' ⊢ ⌜itemCost (insertAll I xs id) < receiptBound GF⌝ := by
  unfold itemCostRcpt
  iintro ⟨⟨-, %Hc⟩, #Hr'⟩
  ihave %Hlt := preceipt_lt (GF := GF) A' $$ Hr'
  ipureintro
  have := itemCost_insertAll_le I xs id
  omega

/-- **The writer's receipt after `Attach`**: `⧖A'`, paying the new items' keys too. -/
theorem itemCostRcpt_attach (A A' : Nat) (I : GMap LeaseItem w64) (xs : List LeaseItem) (id : w64)
    (h : A + keysCost (xs.map (·.Key')) ≤ A') :
    itemCostRcpt (GF := GF) A I ∗ ⧖A' ⊢ itemCostRcpt A' (insertAll I xs id) := by
  unfold itemCostRcpt
  iintro ⟨⟨-, %Hc⟩, #Hr'⟩
  isplitl []
  · iexact Hr'
  · ipureintro
    have := itemCost_insertAll_le I xs id
    omega

/-- The writer's receipt after `Detach`: the same. -/
theorem itemCostRcpt_detach (A : Nat) (I : GMap LeaseItem w64) (xs : List LeaseItem) :
    itemCostRcpt (GF := GF) A I ⊢ itemCostRcpt A (deleteAll I xs) := by
  unfold itemCostRcpt
  iintro ⟨#Hr, %Hc⟩
  isplitl []
  · iexact Hr
  · ipureintro
    have := itemCost_deleteAll_le I xs
    omega

/-- A later receipt pays the item map too. -/
theorem itemCostRcpt_mono (A A' : Nat) (I : GMap LeaseItem w64) (h : A ≤ A') :
    itemCostRcpt (GF := GF) A I ∗ ⧖A' ⊢ itemCostRcpt A' I := by
  unfold itemCostRcpt
  iintro ⟨⟨-, %Hc⟩, #Hr'⟩
  isplitl []
  · iexact Hr'
  · ipureintro; omega

theorem leaseOwn_items_short (γl : GName) (L : List w64) (I : GMap LeaseItem w64) :
    leaseOwn (GF := GF) γl L I ⊢ leaseOwn γl L I ∗ ⌜itemKeysShort I⌝ :=
  leaseOwnW_items_short γl L I none

/-- **The owner's open window is the windows' list's** (auth-lease S4 item 7b): the tie's quarter agrees. -/
theorem leaseOwnW_tie (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin)
    (ws : List LWinRec) :
    leaseOwnW (GF := GF) γl L I w ∗ lessorWinTie γl ws ⊢ leaseOwnW γl L I w ∗ lessorWinTie γl ws ∗
      ⌜lastWin ws = w⌝ := by
  unfold leaseOwnW leaseClosers lessorWinTie winOwn
  iintro ⟨⟨Hf, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcs, %γr, %hs, %Sm, #Hpr,
    Ha, %Hlast, HSm, %ws0, Hw, %Hw⟩, %γr', #Hpr', Ht⟩
  ihave %Hr := lessorPinR_agree γl γr γr' $$ [$Hpr $Hpr']
  subst Hr
  ihave %Hag := monoListAuthOwn_agree γr.2.2.2.2.2.1 _ _ ws0 ws $$ Hw Ht
  obtain ⟨-, rfl⟩ := Hag
  isplitl [Hf Him HI Hcs Ha HSm Hw]
  · iframe Hf
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcs
    isplitr; · ipureintro; exact HC
    isplitr; · ipureintro; exact HIL
    isplitr; · ipureintro; exact HIS
    iexists γr, hs, Sm; iframe Hpr Ha HSm
    isplitr; · ipureintro; exact Hlast
    iexists ws0; iframe Hw; ipureintro; exact Hw
  isplitl [Ht]
  · iexists γr; iframe Hpr Ht
  ipureintro; exact Hw

/-- **A reader slot borrowed from the lessor's pool** with the level-0 token (`levelTok lessorLvl`),
and the loan (`lessorLoan`) that gives it back for the token (`lessorRdPool_giveBackLoan`). -/
theorem lessorRdPool_borrowLoan (γl : GName) (E : CoPset) (HN : ↑lessorPoolN ⊆ E) :
    lessorRdPool (GF := GF) γl ∗ levelTok lessorLvl ⊢ |={E}=> ▷ lessorRdOf γl ∗ lessorLoan γl := by
  iintro ⟨#Hpool, Ht⟩
  ihave #Hpool' := Hpool
  iunfold lessorRdPool at Hpool'
  icases Hpool' with ⟨%γr, #Hpr, #Hinv, #Hw⟩
  imod inv_acc HN $$ Hinv with ⟨Hi, Hclose⟩
  iunfold lessorPoolBody at Hi
  icases Hi with ⟨%b, %m, >Ha, >Hlb, HRs, Hst⟩
  icases Hst with (⟨>%Hle, >Hw'⟩ | >Hf)
  rotate_left
  · ihave %Hab := dghostVar_agree (lrnStock γr) true DFrac.discard false _ $$ Hw Hf
    cases Hab
  icases levelToks_add_one_lt 0 b $$ [Ht Hlb] with ⟨%Hlt, Hlb⟩
  · iframe
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [List.replicate]
  icases HRs with ⟨HR, HRs⟩
  imod ownTokAuth_S (lrnPool γr) b $$ Ha with ⟨Ha, Hl⟩
  imod Hclose $$ [Ha Hlb HRs Hw'] with -
  · inext
    iunfold lessorPoolBody
    iexists b + 1, m'
    iframe Ha Hlb HRs
    ileft
    iframe Hw'
    ipureintro; omega
  imodintro
  iframe HR
  iunfold lessorLoan
  iframe Hpool
  iexists γr
  iframe Hpr
  iunfold threadPool.ownThreadLoan
  iexact Hl

/-- **A reader slot given back to the lessor's pool**, for the loan: the level-0 token back. -/
theorem lessorRdPool_giveBackLoan (γl : GName) (E : CoPset) (HN : ↑lessorPoolN ⊆ E) :
    lessorLoan (GF := GF) γl ∗ lessorRdOf γl ⊢ |={E}=> levelTok lessorLvl := by
  unfold lessorLoan lessorRdPool threadPool.ownThreadLoan
  iintro ⟨⟨⟨%γr, #Hpr, #Hinv, #Hw⟩, %γr', #Hpr', Hl⟩, HR⟩
  ihave %Heq := lessorPinR_agree γl γr γr' $$ [$Hpr $Hpr']
  subst Heq
  imod inv_acc HN $$ Hinv with ⟨Hi, Hclose⟩
  unfold lessorPoolBody
  icases Hi with ⟨%b, %m, >Ha, >Hlb, HRs, Hst⟩
  icases Hst with (⟨>%Hle, >Hw'⟩ | >Hf)
  rotate_left
  · ihave %Hab := dghostVar_agree (lrnStock γr) true DFrac.discard false _ $$ Hw Hf
    cases Hab
  icombine Ha Hl gives %Hb
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  imod ownTokAuth_delete_S (lrnPool γr) b' $$ Ha Hl with Ha
  icases (levelToks_add 0 b' 1).1 $$ Hlb with ⟨Hlb, Htok⟩
  imod Hclose $$ [Ha Hlb HR HRs Hw'] with -
  · inext
    iexists b', m + 1
    simp only [List.replicate]
    iframe Ha Hlb
    isplitl [HR HRs]
    · iframe
    ileft
    iframe Hw'
    ipureintro; omega
  imodintro
  iexact Htok

/-- **A reader slot borrowed from the lessor's pool** with the level-0 token (`levelTok lessorLvl`),
and the step that gives it back for the token. -/
theorem lessorRdPool_borrow (γl : GName) (E : CoPset) (HN : ↑lessorPoolN ⊆ E) :
    lessorRdPool (GF := GF) γl ∗ levelTok lessorLvl ⊢
      |={E}=> ▷ lessorRdOf γl ∗ (lessorRdOf γl ={E}=∗ levelTok lessorLvl) := by
  iintro H
  imod lessorRdPool_borrowLoan γl E HN $$ H with ⟨HR, Hl⟩
  imodintro
  iframe HR
  iintro HR
  iapply lessorRdPool_giveBackLoan γl E HN
  iframe Hl HR

/-- **The lessor's reader pool, stocked** with `n` slots (enough for every thread but one), once
(`lessorPoolAuth`'s half of the stock flag): the flag at `true` for good. -/
theorem lessorRdPool_make (γl : GName) (E : CoPset) (n : Nat) (Hn : threadBound GF ≤ n + 1)
    (HN : ↑lessorPoolN ⊆ E) :
    lessorPoolAuth (GF := GF) γl ∗ ([∗list] _x ∈ List.replicate n (), lessorRdOf γl) ⊢
      |={E}=> lessorRdPool γl := by
  unfold lessorPoolAuth
  iintro ⟨⟨%γr, #Hpr, #Hinv, Hf⟩, HRn⟩
  imod inv_acc HN $$ Hinv with ⟨Hi, Hclose⟩
  unfold lessorPoolBody
  icases Hi with ⟨%b, %m, >Ha, >Hlb, -, Hst⟩
  icases Hst with (⟨-, >Hw'⟩ | >Hf')
  · ihave %Hab := dghostVar_agree (lrnStock γr) true DFrac.discard false _ $$ Hw' Hf
    cases Hab
  imod (dghostVar_update_halves true (lrnStock γr) false false) $$ Hf Hf' with ⟨Hf, -⟩
  imod (dghostVar_persist (lrnStock γr) (1 : Qp).half true) $$ Hf with #Hw
  imod Hclose $$ [Ha Hlb HRn] with -
  · inext
    iexists b, n
    iframe Ha Hlb HRn
    ileft
    iframe Hw
    ipureintro; omega
  imodintro
  iunfold lessorRdPool
  unfold lessorPoolBody
  iexists γr
  isplitr
  · iexact Hpr
  isplitr
  · iexact Hinv
  iexact Hw

/-- The expiry pool's namespace is outside the lessor pool's. -/
theorem lessorPoolN_sub_exp : (↑lessorPoolN : CoPset) ⊆ (⊤ : CoPset) \ ↑leaseExpPoolN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "lessor_pool" ≠ "lease_exp_pool" by decide) x ⟨hx, hp⟩⟩

/-- **A lease's expiry pool, made** of a lock's `actualMaxReaders - 1` spare slots (`slotsPool`'s
count), under `threadBound GF ≤ 2^30 - 1`, for the lessor `γl` (its reader pool's invariant from
`lessorRdInv`). -/
theorem leaseExpPool_init (γl : GName) (R : IProp GF) (E : CoPset) :
    lessorRdInv (GF := GF) γl ∗
      ([∗list] _x ∈ List.replicate (sync.rwmutex.actualMaxReaders.toNat - 1) (), R) ⊢
      |={E}=> □ (⌜threadBound GF ≤ 2 ^ 30 - 1⌝ → ∃ γe γd : GName, leaseExpPool γl γe γd R) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr, #Hpr, -, ⟨%RL, #HpL⟩, -⟩, Hrest⟩
  by_cases hb : threadBound GF ≤ 2 ^ 30 - 1
  · have hn : threadBound GF ≤ 0 + 0 + (sync.rwmutex.actualMaxReaders.toNat - 1) + 1 := by
      rw [sync.rwmutex.actualMaxReaders_unseal]; simp; omega
    imod ownTokAuth_alloc (GF := GF) with ⟨%γe, Hae⟩
    imod ownTokAuth_alloc (GF := GF) with ⟨%γd, Had⟩
    imod ownToks_0 (GF := GF) (lrnPool γr) with Hz
    imod inv_alloc leaseExpPoolN E (leaseExpBody (lrnPool γr) γe γd R) $$ [Hae Had Hz Hrest]
      with #Hinv
    · inext
      unfold leaseExpBody
      iexists 0, 0, (sync.rwmutex.actualMaxReaders.toNat - 1)
      iframe Hae Had Hz Hrest
      isplitr
      · iapply levelToks_zero leaseLvl
      · ipureintro; exact hn
    imodintro
    iintro !> %_
    iexists γe, γd
    unfold leaseExpPool
    iexists γr
    iframe Hpr Hinv
    iexists RL; iexact HpL
  · imodintro
    iintro !> %h
    iexfalso; ipureintro; exact hb h

/-- **One of a lease's expiry slots borrowed** with a right to one (`leaseSlotRight`): a level-0 token,
or a loan of the lessor's reader pool. The copies lent (for tokens, `b`, and for loans, `c`) are fewer
than the live threads: the lease pool's level-0 tokens and the lessor pool's (one per loan of it, and
`c` of those loans are deposited here) are disjoint (`lessorRdInv`'s pool); and the step that gives the
slot back for the right. -/
theorem leaseExp_borrow (γl γe γd : GName) (R : IProp GF) (T : IProp GF) (hS : leaseSlotRight γl T) :
    leaseExpPool (GF := GF) γl γe γd R ∗ T ⊢ |={⊤}=> ▷ R ∗ (R ={⊤}=∗ T) := by
  unfold leaseSlotRight at hS
  rcases hS with rfl | rfl
  · -- a level-0 token: with the lessor pool's tokens, `b + 1 + c < threadBound`
    unfold leaseExpPool
    iintro ⟨⟨%γr, #Hpr, #Hinv, %RL, #HpL⟩, Ht⟩
    imod inv_acc (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
    unfold leaseExpBody lessorPoolBody
    icases Hi with ⟨%b, %c, %m, >Hae, >Hlb, >Had, >Hc, HRs, >%Hle⟩
    imod inv_acc lessorPoolN_sub_exp $$ HpL with ⟨Hj, Hclose2⟩
    icases Hj with ⟨%bL, %mL, >HaL, >HlbL, HRL, HstL⟩
    icombine HaL Hc gives %HcL
    icases levelToks_add_one_lt leaseLvl b $$ [Ht Hlb] with ⟨%Hlt, Hlb⟩
    · iframe
    icases (levelToks_add leaseLvl (b + 1) bL).2 $$ [Hlb HlbL] with Hlbb
    · iframe
    icases persistent_entails_left (levelToks_lt leaseLvl (b + 1 + bL)) $$ Hlbb with ⟨Hlbb, %Hlt2⟩
    icases (levelToks_add leaseLvl (b + 1) bL).1 $$ Hlbb with ⟨Hlb, HlbL⟩
    imod Hclose2 $$ [HaL HlbL HRL HstL] with -
    · inext
      iexists bL, mL
      iframe
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.replicate]
    icases HRs with ⟨HR, HRs⟩
    imod ownTokAuth_S γe b $$ Hae with ⟨Hae, Hloan⟩
    imod Hclose $$ [Hae Hlb Had Hc HRs] with -
    · inext
      iexists b + 1, c, m'
      iframe
      ipureintro; omega
    imodintro
    iframe HR
    iintro HR
    imod inv_acc (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
    icases Hi with ⟨%b, %c, %m, >Hae, >Hlb, >Had, >Hc, HRs, >%Hle⟩
    icombine Hae Hloan gives %Hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    imod ownTokAuth_delete_S γe b' $$ Hae Hloan with Hae
    icases (levelToks_add leaseLvl b' 1).1 $$ Hlb with ⟨Hlb, Htok⟩
    imod Hclose $$ [Hae Hlb Had Hc HR HRs] with -
    · inext
      iexists b', c, m + 1
      simp only [List.replicate]
      iframe
      ipureintro; omega
    imodintro
    iexact Htok
  · -- a loan of the lessor's pool: `b + (c + 1) < threadBound`, the loan's token being the lessor pool's
    unfold leaseExpPool lessorLoan lessorRdPool threadPool.ownThreadLoan
    iintro ⟨⟨%γr, #Hpr, #Hinv, %RL, #HpL⟩, ⟨⟨%γr1, #Hpr1, #Hp, #Hw⟩, %γr2, #Hpr2, Hl⟩⟩
    ihave %Heq1 := lessorPinR_agree γl γr γr1 $$ [$Hpr $Hpr1]
    ihave %Heq2 := lessorPinR_agree γl γr γr2 $$ [$Hpr $Hpr2]
    subst Heq1 Heq2
    imod inv_acc (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
    unfold leaseExpBody lessorPoolBody
    icases Hi with ⟨%b, %c, %m, >Hae, >Hlb, >Had, >Hc, HRs, >%Hle⟩
    imod inv_acc lessorPoolN_sub_exp $$ HpL with ⟨Hj, Hclose2⟩
    icases Hj with ⟨%bL, %mL, >HaL, >HlbL, HRL, HstL⟩
    icombine Hc Hl as Hcl
    icombine HaL Hcl gives %HcL
    icases (ownToks_add 1 c (lrnPool γr)).1 $$ Hcl with ⟨Hc, Hl⟩
    icases (levelToks_add leaseLvl b bL).2 $$ [Hlb HlbL] with Hlbb
    · iframe
    icases persistent_entails_left (levelToks_lt leaseLvl (b + bL)) $$ Hlbb with ⟨Hlbb, %Hlt⟩
    icases (levelToks_add leaseLvl b bL).1 $$ Hlbb with ⟨Hlb, HlbL⟩
    imod Hclose2 $$ [HaL HlbL HRL HstL] with -
    · inext
      iexists bL, mL
      iframe
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.replicate]
    icases HRs with ⟨HR, HRs⟩
    imod ownTokAuth_S γd c $$ Had with ⟨Had, Hd⟩
    icombine Hc Hl as Hc
    imod Hclose $$ [Hae Hlb Had Hc HRs] with -
    · inext
      iexists b, c + 1, m'
      iframe
      ipureintro; omega
    imodintro
    iframe HR
    iintro HR
    imod inv_acc (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
    icases Hi with ⟨%b, %c, %m, >Hae, >Hlb, >Had, >Hc, HRs, >%Hle⟩
    icombine Had Hd gives %Hc1
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    imod ownTokAuth_delete_S γd c' $$ Had Hd with Had
    icases (ownToks_add 1 c' (lrnPool γr)).1 $$ Hc with ⟨Hc, Hl⟩
    imod Hclose $$ [Hae Hlb Had Hc HR HRs] with -
    · inext
      iexists b, c', m + 1
      simp only [List.replicate]
      iframe
      ipureintro; omega
    imodintro
    isplitr
    · iexists γr
      isplitr
      · iexact Hpr
      isplitr
      · iexact Hp
      iexact Hw
    iexists γr
    iframe Hpr Hl

/-- **The owner's item map's facts, through the txn layer's resource**: its keys short, its
leases live (the lease-keys plan: `checkLeasePuts` reads both before `Lookup`). -/
theorem lessorUserW_items (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) :
    lessorUserW (GF := GF) γl L I w ⊢ lessorUserW γl L I w ∗
      ⌜itemKeysShort I ∧ ∀ (it : LeaseItem) (id : w64), I.lookup it = some id → id ∈ L⌝ := by
  unfold lessorUserW
  iintro ⟨Ho, Hrd, Hrv⟩
  ihave ⟨Ho, %HIS⟩ := leaseOwnW_items_short γl L I w $$ Ho
  ihave ⟨Ho, %HIL⟩ := leaseOwnW_items_live γl L I w $$ Ho
  iframe Ho Hrd Hrv
  ipureintro; exact ⟨HIS, HIL⟩

theorem lessorUser_items (γl : GName) (L : List w64) (I : GMap LeaseItem w64) :
    lessorUser (GF := GF) γl L I ⊢ lessorUser γl L I ∗
      ⌜itemKeysShort I ∧ ∀ (it : LeaseItem) (id : w64), I.lookup it = some id → id ∈ L⌝ :=
  lessorUserW_items γl L I none

end defs

end lease
end EtcdGrove
end Perennial
