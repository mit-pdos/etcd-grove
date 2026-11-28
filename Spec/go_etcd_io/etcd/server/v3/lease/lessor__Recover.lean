/-
`(*lease.lessor).Recover(b, rd)` (`lessor.go:600`). Lean-first (no Rocq counterpart); D22
receiver epochs, S8c (2026-10-24), for `applySnapshot`; until the lease-expiry plan's S1
(2026-11-04) an axiom at the trust boundary, now translated and proved
(`Proof/.../lease/lessor__Recover.lean`). (etcd#22861, 2026-11-27) `Recover` returns an error (no
lease read: a record that does not decode) and holds `initAndRecover`'s body, which the PR inlined;
`NewLessor` calls it on the fresh lessor (`specFresh`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecover
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`le.Recover(b, rd)`** of the lessor `lp` (its configuration `lessorCfg`, its mode `mono`) on
the real backend at `oldbe` (its user's half of `le.b`, `lessorBeOn`), the owner's half of the live
set at some `L` with its item map `I` and its close rights (`leaseOwn γl L I`, `leaseRevokers γl
L`) and of the range deleter at some `rd0` (`rdOwn`), onto the real backend `d` whose lease bucket
holds the records `recs`, in key order, each what `Grant` writes (`leaseRecEnc`; absent or empty:
`recs = []`; a part of any bucket set `S` containing `lease`, `rbPart d.γB S r`; the bucket in the
table, tracked, none of its keys a hook's, `mvcc.leaseParams d.P`), every recovered id meeting the
lessor's grant guard (`leaseGranted`; the live set's leases all do, `lessorAuth`), and in the
monotone mode every live id among the records' (a monotone history keeps every lease):
the lessor on `d`, the live set the records' ids in the caller's order `Lr` with no item
(`leaseOwn γl Lr ∅`, `leaseRevokers γl Lr`), the range deleter `rd` (`rdOwn γl rd`), the lease bucket of `d` present
(created if absent) and **the part idle** (`rbOwnIn d.γB S (r.insert "lease" _)`), at two
write-back tokens; and the lessor's history has at some index the recovered snapshot: one lease per
record (fresh `*Lease`s `ls`, `recMap`), no item, each record's TTL raised to the minimum `mt`
(`recTTLs`, the lease-expiry plan's R5). (E3 (c), 2026-11-05; review r1 F5) The records' ids are
added to the ids the lessor ever had (`leaseEver γl U`); one it already had must be live (`id ∈ L`);
with no record, the ids' half is neither taken nor given back (the caller keeps it; a cluster that
grants none holds none). (Review r2 Q, DRAFT 2026-11-06: until then `⌜recs = []⌝ ∨ …` in pre and
post, which could swallow a `leaseEver` handed in at `recs = []`.)

What Go does (`lessor.go:793-831` with etcd#22861): under `le.mu`, the lease bucket created, its
records read (`UnsafeGetAllLeases`, no error at records `Grant` wrote), then `le.b = b`, `le.rd = rd`,
fresh `leaseMap` and `itemMap`, one `Lease` per record into the map, the notifier and the checkpoint
heap re-initialized, `ForceCommit`, `nil` returned (until etcd#22861 `initAndRecover`'s body, after the
field writes). The old leases leave the lessor: their `*Lease`s keep their item sets (frozen, as
after `Revoke`) and their close rights are dropped. (2026-11-04, the lease-expiry plan's S1:
until then an axiom taking an empty bucket and a revocable lessor, and not returning `le.rd`'s
half, which the audit flagged.) (The lease-expiry plan's S2–S4, 2026-11-05: Q-S4 (A), Q-S7, Q-S8)
A record's id need not be new to `U`: one the lessor ever had must be live (`id ∈ L`, so that each
id stays live over an interval of the history); the caller names each record's request `reqOf`
(review r1 F8: until then `rq`), at most its TTL, and for an id of `U` holds its request
(`leaseReqIs`), which every recovered lease then has; and the live set is the records' ids in the
caller's order `Lr` (a permutation of them). (Review r1 F6) A scope restriction: Go recovers any
records; this spec excludes a revoked id granted again (an explicit `ID`), which the revocable
mode's generated ids (`kvGrantIds`) and the monotone mode's `histMono` rule out (with `histCover`:
`ever_live_mono`, every id the lessor ever had live). -/
abbrev lease.lessor.Recover.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (oldbe : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (rd rd0 : GoFunc) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64) (Lr : List w64),
  S go!"lease" → mvcc.leaseParams d.P →
  backend.bktEnts ((r.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc →
  (mono = true → ∀ id ∈ L, id ∈ recs.map (·.1)) → (∀ id ∈ recs.map (·.1), id ∈ U → id ∈ L) →
  (∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) → Lr.Perm (recs.map (·.1)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp γl ∗ lease.lessorCfg lp ∗ lease.lessorModeIs γl mono ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl U) ∗
      □ ([∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨ lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      lease.lessorBeOn lp oldbe ∗ lease.leaseOwn γl L I ∗ lease.leaseRevokers γl L ∗
      lease.rdOwn γl rd0 ∗ □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted γl id) ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗ ownToks d.γB.wb 2 ∗
      backend.rbPart d.γB S r }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty @!!
      go!"Recover")) (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
      (Val #rd))
  {{ RET #(GoInterface.nil); lease.lessorBeOn lp d.be ∗ lease.leaseOwn γl Lr ∅ ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl (U ++ recs.map (·.1))) ∗
      □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      lease.leaseRevokers γl Lr ∗ lease.rdOwn γl rd ∗
      backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB S (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) ∗
      ∃ (i : Nat) (ls : List Loc) (mt : w64), ⌜ls.length = recs.length⌝ ∗
        lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lessorAt γl i (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs) }}

/-- **`le.Recover(b, rd)` on the fresh lessor** (`NewLessor`'s call, etcd#22861, 2026-11-27; until then
`initAndRecover`, `lessor.initAndRecover.spec`): the lessor `lp` not yet shared, its lock `le.mu` the
zero `RWMutex`, its fields `b`, `rd`, `leaseMap`, `itemMap` at any value (the struct literal leaves them
zero), its minimum TTL `mt`, its expiry notifier and checkpoint heap; the real backend at `be`, open,
two write-back tokens and a part of the tracked buckets `S` containing `lease`, whose `lease` bucket
holds the records of `recs`, in key order (`leaseRecEnc`). The lock taken and released (its protocol
state allocated, `init_RWMutex` at `nroot.@"rw"`, and back at `RLocked 0` with every reader token: what
`newLessor_alloc_at` makes the lessor's lock from), `le.b = b`, `le.rd = rd`, the bucket created if
absent and the part idle, one lease per record into a fresh map with a time receipt of their number,
a fresh empty item map, the notifier and the heap re-initialized; no error. -/
abbrev lease.lessor.Recover.specFresh : Prop :=
  ∀ (lp np : Loc) (h : GoSlice) (hx : List (Loc × w64)) (mt : w64) (lm0 im0 : Loc) (b0 : GoInterface)
    (rd0 rd : GoFunc) (γB : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (be : Loc) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (recs : List (w64 × w64 × w64)),
  S mvcc.leaseName → mvcc.leaseParams P →
  backend.bktEnts ((r.lookup mvcc.leaseName).getD ∅) = recs.map lease.leaseRecEnc →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lF go!"mu" lp ↦ (zero_val _root_.Perennial.sync.RWMutex) ∗
      lease.lF go!"b" lp ↦ b0 ∗ lease.lF go!"rd" lp ↦ rd0 ∗
      lease.lF go!"leaseMap" lp ↦ lm0 ∗ lease.lF go!"itemMap" lp ↦ im0 ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      lease.lF go!"leaseExpiredNotifier" lp ↦ np ∗ lease.notifierAt np 1 ∗
      lease.lF go!"leaseCheckpointHeap" lp ↦ h ∗ lease.queueAt h hx 1 ∗
      backend.isBackend γB P W Pk be ∗ backend.bOpen γB qo ∗ ownToks γB.wb 2 ∗
      backend.rbPart γB S r }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty @!!
      go!"Recover")) (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be)))
      (Val #rd))
  {{ RET #(GoInterface.nil); ∃ (lm im : Loc) (ls : List Loc) (h' : GoSlice) (hx' : List (Loc × w64))
      (γm : sync.rwmutex.RWMutexNames),
      ⌜ls.length = recs.length⌝ ∗
      sync.rwmutex.isRWMutex (lease.lF go!"mu" lp) γm (nroot.@"rw") ∗
      sync.rwmutex.ownRWMutex γm (.RLocked 0) ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (),
        sync.rwmutex.ownRLockToken γm) ∗
      lease.lF go!"b" lp ↦ (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be : GoInterface) ∗
      lease.lF go!"rd" lp ↦ rd ∗
      lease.lF go!"leaseMap" lp ↦ lm ∗ lm ↦$ lease.recMap (recs.zip ls) ∗
      lease.lF go!"itemMap" lp ↦ im ∗ im ↦$ (∅ : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) ∗
      ([∗list] p ∈ recs.zip ls, lease.recLease mt p.1 p.2) ∗ ⧖ recs.length ∗
      lease.lF go!"leaseExpiredNotifier" lp ↦ np ∗ lease.notifierAt np 1 ∗
      lease.lF go!"leaseCheckpointHeap" lp ↦ h' ∗ lease.queueAt h' hx' 1 ∗
      backend.bOpen γB qo ∗
      backend.rbOwnIn γB S (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)) }}

end spec

end EtcdGrove
end Perennial
