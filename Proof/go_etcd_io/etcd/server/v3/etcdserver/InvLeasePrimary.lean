/-
**The lessor's primacy decided by the log: the server's state of it** (#90, lease timing S5 stage B,
2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`). Lean-first.

The fix keeps, on `EtcdServer`, the latest applied lease-primary claim (`leaseClaimLatest`, an
`atomic.Pointer[leaseClaim]`, nil for none), the claim under which this member's lessor is primary
(`leaseClaimMine`, an `atomic.Uint64`, 0 while demoted), the lock that orders that field's changes
with the lessor's `Promote`/`Demote` (`leasePrimaryMu`), the latest confirmation of this member's
claim (`leaseConf`, an `atomic.Pointer[leaseConfirmation]`, whose `done` channel is closed once when a
newer confirmation replaces it) and the loop's wake-up channel (`leasePrimaryKickC`, buffered, set by
`start`).

**This slice (the first):** the fields' ownership, enough for the fix's functions to be safe (no
panic, no double close): `srvLeaseClaimInv s` (from `NewServer`: the latest claim, the own claim, the
lock) and `srvLeaseConfInv γk s` (from `start`: the confirmation, the wake-up channel). What it does
not hold yet, the next slice's (`notes/lease-timing-s5.md` §10; ledger 2026-12-06 "the fix's lease-primary
functions"): the agreement of `leaseClaimLatest` with the log (a ghost variable the apply loop holds
half of, so that `LeaseClaimCurrent` says which claim is the latest at its position in the log), the
promotion records `(claim, τ_p)` and the confirmations `(k, τ_c, S)` in a promotion invariant, and the
promises `leaseValidUntil id X`.

- `claimPtrOk p`: `p` is nil or a read-only `leaseClaim`.
- `confPtrOk γk p` (pg40: with its claim's stamp, `stampOkK`): `p` is nil or a read-only `leaseConfirmation` whose `done` is a close-once channel
  (`lease.onceRecv`) with its close token (`token γt`) still unspent.
- `srvLeaseClaimInv s` (persistent), `srvLeaseConfInv γk s` (persistent); the first with the
  configuration's `LeasePromoteExtension` read-only at a value `leasePrimaryLoop` covers
  (`config.leaseExtOk`: `δ/2 > 0`, `config/LeaseWindow.lean`).
- Where they are kept (2026-12-06): `srvLeaseClaimInv s` in the server's fields (`srvFieldsAt`,
  `srvFieldsAtM`, from `NewServer`), both in the reader's view (`srvReadFieldsAt`, `srvReadFieldsAtM`,
  from `start`), `srvLeaseConfInv γk s` in `run`'s (`srvRunFieldsAt`, from `start`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.config.LeaseWindow
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeInv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev srvClaimLatestAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"leaseClaimLatest" s
abbrev srvClaimMineAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"leaseClaimMine" s
abbrev srvLeasePrimaryMuAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"leasePrimaryMu" s
abbrev srvLeaseConfAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"leaseConf" s
abbrev srvLeaseKickCAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"leasePrimaryKickC" s
/-- The configuration's `LeasePromoteExtension` (`D`'s field; `srvCfgFieldAddr s go!"LeasePromoteExtension"`). -/
abbrev srvLeaseExtAddr (s : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"LeasePromoteExtension"
    (structFieldRef EtcdServer go!"Cfg" s)

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The namespace of the lease-primary fields' invariants. -/
def srvLeasePrimaryN : Namespace := nroot .@ "server_lease_primary"

/-- **A claim pointer**: nil (no claim applied), or a read-only `leaseClaim` (`ApplyLeasePrimary` and
`loadLeaseClaim` store a fresh one and never write it again). -/
def claimPtrOk (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ c : leaseClaim, p ↦□ c)

instance claimPtrOk_persistent (p : Loc) : Persistent (claimPtrOk (GF := GF) p) := by
  unfold claimPtrOk; infer_instance

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **A claim pointer at the claim `c`**
(persistent): nil at `c = 0` (no claim applied), or a read-only `leaseClaim` numbered `c`. -/
def claimPtrAt (p : Loc) (c : w64) : IProp GF :=
  iprop(⌜p = null ∧ c = W64 0⌝ ∨ ∃ lc : leaseClaim, p ↦□ lc ∗ ⌜lc.number' = c⌝)

instance claimPtrAt_persistent (p : Loc) (c : w64) : Persistent (claimPtrAt (GF := GF) p c) := by
  unfold claimPtrAt; infer_instance

/-- **The claim `loadLeaseClaim` sets** from the backend's record (`number`, `ok`): `number` if there is one,
else `0` (nil). -/
def claimOf (n : w64) (ok : Bool) : w64 := if ok then n else W64 0

end defs

section defsClaim
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [lease_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 r46, the coordinator's option (i), ledger 2026-12-09 r46) **The own claim `m` and the lessor's epoch**
(persistent): `m = 0` (demoted), or the server's lessor field holds a lessor `lp` of some name `γl`, with its reader
pool, whose epoch has reached the claim (`epochLb γl (uint.nat m)`): `leasePromote` stores its claim after `Promote`
raised the epoch to at least it. The name is the tie's own (`lessorOk`'s is existential, and nothing maps a lessor's
location to one name), so a reader of the claim (`revokeExpiredLease`) takes the lessor's invariant and pool from here.
(#90 pg80, ledger pg78 (A), coordinator-E #84 7613216017) With the server's pins at the KV names `γk` (`srvWPins`,
`leasePromote`'s from the apply thread's `lessorEpoch`), through which `leaseRenewAsPrimary` reads `Renew`'s witness.
(#90 LT, ledger Session 40, gap (b)) The name is the server's lessor name `γl0` (`srvLeaseClaimInv`'s; at a server,
the store's `mvccLeases E.γ`, at which the apply thread's `lessorEpoch` is and `leasePromote` promotes). -/
def claimMineTie (γk : KVNames) (s : Loc) (m : w64) (γl0 : GName) : IProp GF :=
  iprop(⌜m = W64 0⌝ ∨ ∃ (lp : Loc) (γl : GName), ⌜γl = γl0⌝ ∗
    structFieldRef EtcdServer go!"lessor" s ↦□ lease.lessorIface lp ∗ lease.lessorInv lp γl ∗
      lease.lessorRdPool γl ∗ lease.epochLb γl (uint.nat m) ∗ srvWPins γk γl ∗
      lease.lessorNx γl (lease.nxOf γk.lm γk.au))

instance claimMineTie_persistent (γk : KVNames) (s : Loc) (m : w64) (γl0 : GName) :
    Persistent (claimMineTie (GF := GF) γk s m γl0) := by
  unfold claimMineTie; infer_instance

/-- **The server's claim fields** (persistent, from `NewServer`): `leaseClaimLatest` and
`leaseClaimMine` in an invariant, and `leasePrimaryMu` a lock (its invariant `True` in this slice: the next
slice's ties `leaseClaimMine` to the lessor's promotion under it); and the configuration's
`LeasePromoteExtension`, read-only, at a value `leasePrimaryLoop`'s ticker takes (`config.leaseExtOk`) and
whose extension is the cluster's `D` (`sint.Z (config.leaseD x) = D`, from `NewServer`'s `lease.minTTLCfg_D`;
ledger 2026-12-11 pg51 (2): `waitLeaseAckWindow`'s bound). (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) `leaseClaimLatest` at the claim `c`
(`claimPtrAt`: nil iff `c = 0`, else numbered `c`) that the invariant's half of the ghost variable `γcl` holds
(the apply thread's half, `apply.claimHalf`, the other): `ApplyLeasePrimary` and `loadLeaseClaim`, the apply
thread's, move both; `LeaseClaimCurrent` with the apply thread's half reads it. `leaseClaimMine` any value.
(#90 pg80, ledger pg78 (A)) At the KV names `γk` (the own claim's tie, `claimMineTie γk`), `D` their `γk.lt.D`. -/
def srvLeaseClaimInv (s : Loc) (γcl : GName) (γk : KVNames) (γl0 : GName) : IProp GF :=
  iprop(inv srvLeasePrimaryN iprop(∃ (pl : Loc) (m c : w64),
      sync.atomic.ownPointer (T' := leaseClaim) (srvClaimLatestAddr s) (DFrac.own 1) pl ∗ claimPtrAt pl c ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) c ∗
      sync.atomic.ownUint64 (srvClaimMineAddr s) (DFrac.own 1) m ∗ claimMineTie γk s m γl0) ∗
    sync.isMutex (srvLeasePrimaryMuAddr s) iprop(True) ∗
    ∃ x : w64, srvLeaseExtAddr s ↦□ x ∗ ⌜config.leaseExtOk x ∧ sint.Z (config.leaseD x) = γk.lt.D⌝)

instance srvLeaseClaimInv_persistent (s : Loc) (γcl : GName) (γk : KVNames) (γl0 : GName) :
    Persistent (srvLeaseClaimInv (GF := GF) s γcl γk γl0) := by
  unfold srvLeaseClaimInv; infer_instance

end defsClaim

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (the claim tie's ghost) **The caller's optional half of the claim**: `LeaseClaimCurrent`'s (the apply
thread's `dispatch` lends its half, `some cl`; `confirmLeaseClaim` has none). (#90 S7b, pg34) A `¼` since the
floor took the other `¼` (`apply.claimHalf`). -/
def claimHalfOpt (γcl : GName) : Option w64 → IProp GF
  | none => iprop(True)
  | some c => dghostVar γcl (DFrac.own (1 : Qp).half.half) c

/-- (the claim tie's ghost) **What `LeaseClaimCurrent(claim)`'s answer `b` says** with the caller's half at
`cl`: a claim other than `0` is current iff it is `cl`; nothing without the half. -/
def claimAnsOk (claim : w64) (b : Bool) : Option w64 → Prop
  | none => True
  | some cl => claim ≠ W64 0 → b = decide (claim = cl)

/-- The wake-up channel's states: never closed (a send on a closed channel panics; nothing closes
it). -/
def kickStateOk : ChanState Unit → Prop
  | .Closed _ => False
  | _ => True

/-- **A confirmation pointer**: nil, or a read-only `leaseConfirmation` whose `done` is a close-once
channel with its close token: `confirmLeaseClaim`'s `Swap` takes the token of the confirmation it
replaces, and closes that one's `done` with it, once. (#90 S7b, pg40; coordinator-E #84 7601674157, 7602090655,
7602306279) In a revocable deployment, a confirmation of a claim other than `0` carries a registered real time
validated for its claim (`stampOkK`: `confirmLeaseClaim` makes it from `leaseFreshRead`'s registration;
`start`'s first confirmation, of claim `0`, needs none). (#90 S8a, pg46; coordinator-E #84 7604177046) With it, the
confirmation's `at` a reading of this boot at that real time (`lease.xAnchorAt`). -/
def confPtrOk (γk : KVNames) (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ (c : leaseConfirmation) (γt : GName),
    p ↦□ c ∗ lease.onceRecv c.done' γt ∗ token γt ∗
    (⌜γk.lm = .revocable⌝ -∗ (⌜c.claim' ≠ W64 0⌝ → ∃ τc : Rat, stampOkK γk c.claim' τc ∗
      lease.xAnchorAt c.at' τc)))

/-- **The server's confirmation and wake-up fields** (persistent, from `start`): `leaseConf` in an
invariant at a `confPtrOk` pointer, and `leasePrimaryKickC` a read-only buffered channel of
`struct{}` (`make(chan struct{}, 1)`) any goroutine may send to and receive from. (#90 S7b, pg40) At the
server's KV names `γk` (the confirmations' stamps, `confPtrOk γk`). -/
def srvLeaseConfInv (γk : KVNames) (s : Loc) : IProp GF :=
  iprop(inv srvLeasePrimaryN iprop(∃ pc : Loc,
      sync.atomic.ownPointer (T' := leaseConfirmation) (srvLeaseConfAddr s) (DFrac.own 1) pc ∗ confPtrOk γk pc) ∗
    ∃ (kc : GoChan) (γch : ChanNames), srvLeaseKickCAddr s ↦□ kc ∗ isChan kc γch Unit ∗
      inv srvLeasePrimaryN iprop(∃ st : ChanState Unit, ownChan γch Unit st ∗ ⌜kickStateOk st⌝))

instance srvLeaseConfInv_persistent (γk : KVNames) (s : Loc) :
    Persistent (srvLeaseConfInv (GF := GF) γk s) := by
  unfold srvLeaseConfInv; infer_instance

/-- **The lease-primary fields `start` sets** (lease timing S5 stage B, 2026-12-06), owned from
`NewServer` to `start` (the built bundles' `"Hlc"`, beside `leaderChanged`): `leasePrimaryKickC`'s
cell and `leaseConf`'s atomic pointer, of which `start` makes `srvLeaseConfInv`. -/
def srvLeaseStartOwn (s : Loc) : IProp GF :=
  iprop((∃ kc : GoChan, srvLeaseKickCAddr s ↦ kc) ∗
    ∃ pc : Loc, sync.atomic.ownPointer (T' := leaseConfirmation) (srvLeaseConfAddr s) (DFrac.own 1) pc)

end defs

end EtcdGrove
end Perennial
