/-
`(*lease.lessor).Recover(b, rd)` (`lessor.go:600`). Lean-first (no Rocq counterpart); D22
receiver epochs, S8c (2026-10-24), for `applySnapshot`; until the lease-expiry plan's S1
(2026-11-04) an axiom at the trust boundary, now translated and proved
(`Proof/.../lease/lessor__Recover.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecover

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

What Go does (`lessor.go:600-609`, `initAndRecover` `:808-835`): under `le.mu`, `le.b = b`,
`le.rd = rd`, fresh `leaseMap` and `itemMap`, then `initAndRecover`
(`lessor.initAndRecover.spec`: the lease bucket created, its records read, `MustUnsafeGetAllLeases`,
one `Lease` per record into the map, the notifier and the checkpoint heap re-initialized,
`ForceCommit`). The old leases leave the lessor: their `*Lease`s keep their item sets (frozen, as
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
`ever_live_mono`, every id the lessor ever had live). (#90 r35, H4) Each record's remaining TTL is `0` (what `Grant`
writes; the deployments have no checkpointer: ledger 2026-12-09 r34). (#90 r36, §2.1) The apply side's half of the
lessor's epoch at some `ε` that ended (`epochHalf γl ε ∗ epochEnded γl ε`: the lessor is not primary, the caller demoted
it), given back: the recovered leases' expiry records are all `forever` (ledger 2026-12-09 r36). (#90 r38) Each record's
TTL is at most `MaxLeaseTTL` (what `Grant` writes when its lessor's `minLeaseTTL` is: the lessor keeps every live
lease's TTL in `ttlInv`, which `Promote` reads; ledger 2026-12-09 r38). (#90 pg66, S8c's (B), ledger pg65 (R1),
coordinator-E #84 7609725506) Each record's TTL record (`lease.ttlRec`) at the lessor's minimum, as `Grant`'s wand: the
lessor keeps one for every live lease (`ttlTie`), and `Recover`'s leases are the records'. (D11 (b) step (ii) slice 4, ledger R-bk `d797074fd69`, confirmed by E `bb4a76ab190`: at the batch
lock's view-indexed client resource `Pr`, with the caller's one-shot update `rbUpdS Pr S bk bk'` to the part's
end contents, spent under the lock just before the `Unlock`; callers at `Pr := True` take `rbUpdS_true`.) -/
abbrev lease.lessor.Recover.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (oldbe : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (rd rd0 : GoFunc) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64) (Lr : List w64) (ε : Nat)
    (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"lease" → mvcc.leaseParams d.P →
  backend.bktEnts ((r.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc →
  (mono = true → ∀ id ∈ L, id ∈ recs.map (·.1)) → (∀ id ∈ recs.map (·.1), id ∈ U → id ∈ L) →
  (∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) → Lr.Perm (recs.map (·.1)) →
  (∀ x ∈ recs, x.2.2 = W64 0) → (∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp γl ∗ lease.lessorCfg lp ∗ lease.lessorModeIs γl mono ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl U) ∗
      □ ([∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨ lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      □ (∀ (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗ ∀ mt : w64,
        lease.lF go!"minLeaseTTL" lp ↦□ mt -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL mt tr))) ∗
      lease.lessorBeOn lp oldbe ∗ lease.leaseOwn γl L I ∗ lease.leaseRevokers γl L ∗
      lease.rdOwn γl rd0 ∗ □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted γl id) ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB qo ∗ ownToks d.γB.wb 2 ∗
      backend.rbPart d.γB S r ∗ lease.epochHalf γl ε ∗ lease.epochEnded γl ε ∗
      backend.rbUpdS Pr S r (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty @!!
      go!"Recover")) (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
      (Val #rd))
  {{ RET #(); lease.lessorBeOn lp d.be ∗ lease.leaseOwn γl Lr ∅ ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl (U ++ recs.map (·.1))) ∗
      □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      lease.leaseRevokers γl Lr ∗ lease.rdOwn γl rd ∗
      backend.bOpen d.γB qo ∗ lease.epochHalf γl ε ∗
      backend.rbOwnIn d.γB S (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) ∗
      ∃ (i : Nat) (ls : List Loc) (mt : w64), ⌜ls.length = recs.length⌝ ∗
        lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lessorAt γl i (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs) }}

end spec

end EtcdGrove
end Perennial
