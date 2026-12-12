/-
`(*lessor).Grant` (`server/lease/lessor.go`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`, `LessorBackend.lean`. Over mvcc's
API (strict M1, 2026-11-05): `notes/mvcc-api-clients/ServerSpecs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.lease.MvccShapes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api srvApi

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `le.Grant(id, ttl)`, by the lease owner (`leaseOwn γl L`: the apply thread) under the batch
lock's critical-section contract: for `id` 0, a TTL above `MaxLeaseTTL` or a lease already
granted (`id ∈ L`), one of the lessor's errors, nothing changed (`Pre` back); otherwise the new
lease `l` (its `ID` and `ttl` read-only: its `ttl` the larger of `ttl` and the lessor's minimum),
`id` added to the live set, its record written to the backend (`Post`). Since D19n (2026-10-18)
only a lease the lessor's grant guard admits (`leaseGranted γl id`), which the lessor's lock then
keeps for every lease of its map. (Unit T3, L2b) The owner's item map `I` is unchanged: the new
lease's item set is empty. (L3c, 2026-10-27) The error case exactly when `id` is 0, the TTL above
`MaxLeaseTTL` (`946080000`) or `id` live; the new lease's TTL is `grantTTL` of the lessor's
minimum (its `minLeaseTTL`) and `ttl`, and its record (`leaseEnc` of the id, that TTL and a
remaining TTL of 0) is put into the tracked buckets `Rb` holds, under the id's 8 big-endian bytes;
on an error they are left. (The lease-grant plan's D2, 2026-11-02) The new lease is in the lessor's
history (`leaseLiveFrom γl 0 id l`: the snapshot `Grant` appends under `le.mu`, with `l` at `id`),
which a monotone lessor keeps (`leaseGrantedAt_of_live`). (The lease-expiry plan's E3 (c),
2026-11-05) The ids the lessor ever had, `U` (`leaseEver`): `id` must be new to them unless the
lessor is monotone (so that an id is live over an interval of the history), and is added. (The
lease-expiry plan's S2–S4, Q-S8, 2026-11-05) The new lease's request is `ttl` (`leaseReqIs`): every
TTL the history gives `id` is at least `ttl` (`leaseTTLAt_ge_req`). (Strict M1, 2026-11-05: the
frozen draft's `lessor.Grant.specA`, `notes/mvcc-api-clients/ServerSpecs.lean` §5: the
critical-section contract over mvcc's API's `hookRun`, `csContractA`, the hook a `GoFunc`; merged
with `lean`'s on 2026-11-06.)
(auth-lease S4 item 7b, 2026-11-17) In any window `w` of the owner (`leaseOwnW`), passed through: the snapshot
it pushes keeps the item map. (Lease stage B, #90 ruling 1 (b), ledger 2026-12-08) The apply thread's half of the
lessor's epoch `ε` (`epochHalf`, given back), and the grant's payload `Wg γl id ε` (or the epoch ended: a grant by a
lessor that is not primary records no entry). (#90 pg54, 5e text 1a, ledger 2026-12-10 pg22/pg23) The payload only
for a grant that succeeds (`id ≠ 0`, the TTL at most `MaxLeaseTTL`, `id` not live): a failing grant appends no entry,
and the caller's payload (`srvWg`) holds only of a granted id. (#90 S8c, ledger pg53 (B)) And, for a grant that
succeeds, the new lease's TTL record (`ttlRec`) at the TTL it gets from the lessor's minimum (its `minLeaseTTL` cell),
which the lessor keeps with the lease. (#90 pg89, ledger pg85 G1, coordinator-E #84 7616416261) The grant's
real-time lower bound `τ0` (real time has reached it, `reachedBy τ0`, or it is not positive, as `Promote.spec`'s `X`),
named by the payload `Wg γl id ε τ0`: the grant's reading is at or after it. (#90 keepAliveOnce LT A5, coordinator-E
#84 7644658959, ledger 2026-12-12 Session 14) The apply thread's half of the lease-map tie's anchors `ans` (`ltOwn`),
a certificate at the raft index `a` for the domain with `id` added to the last anchor's (`ltCertAt`), `a` above the
last anchor's index: a grant that succeeds appends the anchor `(j, a, id :: D)` (`j` the new snapshot's index; ledger 2026-12-12 Session 15),
a refused one gives `ltOwn γl ans` back. -/
abbrev lease.lessor.Grant.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (id ttl : w64) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (P : IProp GF) (f : GoFunc) (T Ln R : IProp GF) (Rb : GMap GoString backend.BktData → IProp GF)
    (rb : GMap GoString backend.BktData) (Pre Q Post : IProp GF) (U : List w64) (w : Option lease.LWin) (ε : Nat) (τ0 : Rat)
    (a : Nat) (ans : List lease.LtAnc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lease.lessorInv lp γl ∗
      lease.lessorCfg lp ∗ lease.lessorBackend lp P #f T Ln R Rb ∗ lease.leaseOwnW γl L I w ∗
      lease.leaseRevokers γl L ∗ csContractA P f Pre Q Post ∗ T ∗ Ln ∗ R ∗ Rb rb ∗
      lease.leaseGranted γl id ∗ lease.leaseEver γl U ∗ (lease.lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗
      lease.epochHalf γl ε ∗ (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
      (lease.epochEnded γl ε ∨ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ lease.lessorWg γl id ε τ0)) ∗
      □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        lease.ttlRec γl id (sint.Z (lease.grantTTL mt ttl))) ∗
      lease.ltOwn γl ans ∗ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗
        ∀ (x : lease.LtAnc) (D : List w64), ⌜ans.getLast? = some x ∧ D = x.2.2⌝ -∗
        lease.ltCertAt γl (a, id :: D)) ∗ ⌜∀ x, ans.getLast? = some x → x.2.1 < a⌝ }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
      @!! go!"Grant")) (Val #id)) (Val #ttl))
  {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); R ∗ Ln ∗ lease.epochHalf γl ε ∗
      ((⌜err ≠ GoInterface.nil ∧ (id = W64 0 ∨ 946080000 < sint.Z ttl ∨ id ∈ L)⌝ ∗
        lease.lessorErrIs err ∗ lease.leaseOwnW γl L I w ∗ lease.leaseRevokers γl L ∗ Pre ∗ Rb rb ∗
        lease.leaseEver γl U ∗ lease.ltOwn γl ans) ∨
      (⌜err = GoInterface.nil ∧ l ≠ null ∧ id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ ∗
        lease.leaseOwnW γl (L ++ [id]) I w ∗ lease.leaseRevokers γl (L ++ [id]) ∗ Post ∗
        lease.lsF go!"ID" l ↦□ id ∗ lease.leaseLiveFrom γl 0 id l ∗
        ∃ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lsF go!"ttl" l ↦□ lease.grantTTL mt ttl ∗
        Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse
          (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) ∗
        lease.leaseEver γl (U ++ [id]) ∗ lease.leaseReqIs γl id ttl ∗
        ∃ (j : Nat) (x : lease.LtAnc), ⌜ans.getLast? = some x⌝ ∗
          lease.ltOwn γl (ans ++ [(j, a, id :: x.2.2)]))) }}

end spec

end EtcdGrove
end Perennial
