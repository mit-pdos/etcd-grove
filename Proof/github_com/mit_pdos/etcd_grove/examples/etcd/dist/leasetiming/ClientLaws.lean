/-
Lean-first (no Rocq counterpart).

**The lease-timing workload's client-call laws** (etcd-grove#90 S5 stage C, `notes/lease-timing-scw-proof.md`, "The
node side"): the lease calls of the cache machine, each a Hoare triple shaped like a callee spec, stated as
`abbrev <name>.law : Prop`. The workload's proofs take them as hypotheses (CLAUDE.md, "Import tiers: a proof takes
a linked lemma as a law"), so they do not wait on the server-side changes that will prove them. The texts are the
ledger's (`notes/specs-only/ledger.md`, "2026-12-07: the `Serve_dist`-cone lease change set", changes (2) and (3)
and decision 1, and the 2026-12-06 entry below it):

- `grantPromise.law`: `Lease_GrantLive_dist.spec` with the caller's choice `oτ` (change (3)), the minted revoke
  right (decision 1) and the id's grant-once token `grantedOnce` (ledger 2026-12-09);
- `keepAliveOnce.law`: `(*lessor).KeepAliveOnce` at the view (the 2026-12-06 entry's text with decision 1);
- `revoke.law`: `Lease_RevokeLive_dist` with `R := revokeTok Γ id g`, consumed (change (2)).

The promises and the revoke right are per grant (`validUntil Γ L g X`, `revokeTok Γ L g`; phase-2 decision 1,
2026-12-07): `g` is the ordinal of the grant among the cluster's grants of the id `L` (`LeaseValidUntil.lean`), which
`Grant`'s success names: `0`, since the laws are at `.revocable`, where an id is granted once (ledger 2026-12-09,
"`grantPromise.law` names ordinal `0`"; etcd grants an id again once its lease is gone only for explicit ids, which our
clients never send). `KeepAliveOnce` and `Revoke` name only the id: what they say of a grant `g` is stated for any `g` the caller
names (its own, in the workload). The re-grant hazard (an id re-granted while an earlier grant's holder still acts on
it by id) does not arise (#90 D3, ledger 2026-12-11, coordinator-E #84 7637848599): at `.revocable` the committed log's
grant ids are distinct (`kvGrantIds_nodup`, `GrantFresh.lean`) and a revoked lease is in no later prefix's table
(`kvLeases_revoked_gone`), so an id is granted at most once in the cluster's history.

(#90 D3) `revokeTok Γ L g` and `grantedOnce Γ L` are the KV level's `revokeTokK Γ.kv L` and `grantedOnceK Γ.kv L`
(`LeaseValidUntil.lean`), which the server mints at the grant's commit. Until D3 `revokeTok` was a token at `Γ.rt L g`,
a constant name, so `grantPromise.law`'s post was unsatisfiable after a second grant (`notes/lease-stage-b.md`, "D3").

Not here (stopped, #90: with auth off at `.revocable` no client KV update is satisfiable today): the leased
`txn.Commit` (law (a)) and the `own/k` law (law (e)).

`validUntil Γ L g X` is, by definition, the KV level's `validUntilK Γ.kv L X` (2026-12-08, review 7503765041 item 3;
ledger "the client's promise vocabulary is the KV level's, per id"): so `grantPromise.law`'s and `keepAliveOnce.law`'s
success posts give `validUntilK Γ.kv L (promiseUntil τ0 t)`, the promise the server's expiry evidence `expiryEvK Γ.kv L`
is about (`validUntil_eq_K`), and the `g` of `validUntil` indexes nothing (at `.revocable` an id is granted once:
`kvGrantIds`). `promiseUntil` is the KV level's `promiseUntilK` (`promiseUntil_eq_K`).

Defs tier (no proof but `validUntil_eq_K`, a `rfl`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientViewDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseValidUntil

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client Clock go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.view

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- Real time has reached `τ0`, if the caller chose one: `True` at `none`. -/
def realTimeLbO : Option Nat → IProp GF
  | none => iprop(True)
  | some τ0 => realTimeLb τ0

instance realTimeLbO_persistent (oτ : Option Nat) : Persistent (realTimeLbO (GF := GF) oτ) := by
  cases oτ <;> unfold realTimeLbO <;> infer_instance

/-- **Grant `g` of lease `L` has ended, for a holder of its revoke right**: a client holding `revokeTok Γ L g` (so no
client revoked that grant) learns that every promise of the grant has passed. `KeepAliveOnce`'s not-found arm, and
its success arm when the id's live grant is a later one. -/
def grantEnded (Γ : DistView) (L : w64) (g : Nat) : IProp GF :=
  iprop(revokeTok Γ L g -∗ □ ∀ X : Rat, validUntil Γ L g X -∗ ∃ n : Nat, realTimeLb n ∗ ⌜X ≤ (n : Rat)⌝)

/-- **The client's promise is the KV level's** (by definition): what the laws' success posts give is the promise
`expiryEvK Γ.kv L` speaks of. -/
theorem validUntil_eq_K (Γ : DistView) (L : w64) (g : Nat) (X : Rat) :
    validUntil (GF := GF) Γ L g X = validUntilK Γ.kv L X := rfl

/-- **(b) `(*lessor).Grant(ctx, ttl)` with the promise and the minted revoke right** (`Lease_GrantLive_dist.spec`
extended per the ledger's change (3) and decision 1). The caller chooses `oτ`: at `some τ0` it holds `realTimeLb τ0`
(it read its clock before sending), and the reply's lease is promised until `promiseUntil τ0 m.ttl`; at `none` the
post is `Lease_GrantLive_dist.spec`'s plus the right. Success names the new grant's ordinal among the cluster's grants
of the id `m.id`, which at `.revocable` is `0` (ledger 2026-12-09, "`grantPromise.law` names ordinal `0`", approved by
coordinator-E, #84 7549290249): an id is granted once there (`kvGrantIds_nodup`, `GrantFresh.lean`, through the gRPC
registration `R := m.2 = 0` and `LeaseGrant.spec`'s E3 premise: our clients send no explicit id), so the success mints
`revokeTok Γ m.id 0` and promises `validUntil Γ m.id 0 …`. The workload needs it for its per-lease exclusive token (the
owner's own `Revoke`). The success also mints `grantedOnce Γ m.id` (ledger 2026-12-09, "lease-timing's
`grantPromise.law` mints `grantedOnce`", coordinator-E #84 7550084672): an exclusive per-id token that no law consumes,
from the same fact (the id is granted once at `.revocable`), so that a holder keeping it knows that no later grant
returns `m.id` (the re-grant sequence of `notes/lease-timing-scw-proof.md`, Phase 5, "Session 6"). Not covered: a
client sending explicit lease ids at `.revocable` (E3's scope). (#90 D3) The pre holds the clock mirror's invariant
`clockTieInv Γ.kv` (persistent; the workload's, `ltNodeShare_tie`), which raises the caller's `realTimeLbO oτ` to the
KV level's `realTimeLbKO Γ.kv oτ` that `Lease_GrantLive_dist.spec` takes (`clockTieInv_raise`). -/
abbrev grantPromise.law : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ttl : w64) (oτ : Option Nat),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  -- (#90 D1 (a) P3b) at a capped cluster the cap TTL (`leaseGrantLiveM`'s, from the trusted
  -- `etcdLeaseGrantSpecLiveV`'s `leaseRightPre`)
  (Γ.kv.lt.cap = true → sint.Z ttl = 946080000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ realTimeLbO oτ ∗ clockTieInv Γ.kv ∗
      -- (#90, ledger 2026-12-08) the client's lease right at the view's KV names (`Lease_GrantLive_dist`'s): grants,
      -- and revocations only when told the expiry evidence (the guarded right); the workload builds it from its own
      -- invariant over the KV half, not from `kvHalfInv` (ledger 2026-12-08, "the guarded right", (iii))
      kvLeaseRight Γ.kv }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Grant"))
      (Val #(GoInterface.ok ctx))) (Val #ttl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseGrantRespM,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" resp ↦□ m.id ∗
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"TTL" resp ↦□ m.ttl ∗
        ⌜m.id ≠ W64 0⌝ ∗ (∃ mid : w64, ⌜M mid⌝ ∗ ∃ (i : Nat) (l : Loc),
          lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id ttl) ∗
        (∀ τ0 : Nat, ⌜oτ = some τ0⌝ -∗ validUntil Γ m.id 0 (promiseUntil (τ0 : Rat) m.ttl)) ∗
        revokeTok Γ m.id 0 ∗ grantedOnce Γ m.id) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-- **(c) `(*lessor).KeepAliveOnce(ctx, L)` at the view** (the ledger's 2026-12-06 text, with decision 1). The caller
read its clock before sending (`realTimeLb τ0`). Go's `KeepAliveOnce` retries until a reply or a halting error, and
turns a reply of TTL `≤ 0` into `ErrLeaseNotFound` with the reply. The request names only the id; the law speaks of
any grant `g` of it the caller names (its own). So: a reply of TTL `t > 0`, no error, and the id's live grant `g'`
promised until `promiseUntil τ0 t`, which is `g` or else `g` has ended (`grantEnded`: the reply renewed a later grant
of the id, possible only if the id was granted again after `g` expired); or a reply of TTL `t ≤ 0` with an error, and
grant `g` has ended for the holder of its right (the server's expiry evidence `expiryEvK Γ.kv L`, at the KV level's
real time: no grant of the id is live, so none of `g`'s promises outlives it unless a client revoked `g`, which the
holder of its right excludes); or an error and no reply. (Session 59, #90 E3 after E2 (ii-b)) The caller has seen the
grant commit (`grantSeenK Γ.kv L`): the request carries the grant witness, without which the server's TTL-0 reply says
nothing; the promise is under S3 (`ClockStepSat`), and the KV level's real time is the extension's through
`clockTieInv Γ.kv`. The success arm's promise is `validUntilK Γ.kv L
(promiseUntil τ0 t)` (`validUntil`'s definition): `renew` extends the cache's deadline from it (`leasetiming.go:336`),
and the owner's later `Put` (line 289) checks against that later deadline. The wand consumes the right, as the ledger's text; the
workload drops ownership there anyway. (The success arm's `g' ≠ g` case is harmless: `validUntil` is per id
(`validUntil_eq_K`), so its promise `validUntil Γ L g' X` is `validUntil Γ L g X`, and `grantEnded Γ L g` with the
holder's `revokeTok Γ L g` makes it past (`realTimeLb X`): `renew`'s deadline from it has already passed, and the
owner's `Put` check at line 289 fails. The arm is also unreachable at `.revocable`, where an id is granted once.) -/
abbrev keepAliveOnce.law : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (L : w64) (g : Nat) (τ0 : Nat),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  ClockStepSat Clock.ReadingCond →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ realTimeLb τ0 ∗ clockTieInv Γ.kv ∗
      -- (Session 57) `keepAliveOnce`'s `context.WithCancel(ctx)` needs it
      _root_.Perennial.context.isContext ctx cd ∗
      -- (Session 59, #90 E3 after E2 (ii-b)) the lease's grant has committed: the request carries the grant witness
      -- (`oPg = some _`), without which a TTL-0 reply says nothing; and `Recv`'s `io.EOF` status fact (Session 58)
      grantSeenK Γ.kv L ∗ client.eofOk }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"KeepAliveOnce"))
      (Val #(GoInterface.ok ctx))) (Val #L))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜resp ≠ null⌝ ∗ ∃ t : w64,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseKeepAliveResponse go!"TTL" resp ↦□ t ∗
        ((⌜err = GoInterface.nil ∧ 0 < sint.Z t⌝ ∗ ∃ g' : Nat, validUntil Γ L g' (promiseUntil (τ0 : Rat) t) ∗
            (⌜g' = g⌝ ∨ grantEnded Γ L g)) ∨
         (⌜err ≠ GoInterface.nil ∧ sint.Z t ≤ 0⌝ ∗ (revokeTok Γ L g -∗ expiryEvK Γ.kv L)))) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-- **(d) `(*lessor).Revoke(ctx, id)`, auth off, revocable mode** (the ledger's proposed `Lease_RevokeLive_dist`, change
(2), with `R := revokeTok Γ id g`): the caller's update of the KV by the revocation (`kvAu1`, boxed: the client may send
it more than once), and the revoke right of the caller's grant `g` of `id`, consumed (the right goes with the
revocation). The request names only the id: the law is sound only if the id's live grant, if any, is `g` when the
revocation applies, which a re-grant of the id after `g` expired would break (the revocation would end another
client's grant `g'` before its promises); at `.revocable` there is no re-grant (#90 D3: the log's grant ids are
distinct, `kvGrantIds_nodup`, and a revoked lease is in no later table, `kvLeases_revoked_gone`). `nil` and the reply,
and the update's result at the state it fired at; or an error and no reply. A client revoking a lease it did not grant
(Go allows it; no workload of ours does) is outside what this law covers: it holds no right to give. The KV update in the
pre is the workload's (its `release` takes it from its caller). (#90 D3) `Lease_RevokeLive_dist.spec`, the right its
`revokeTokK` (#90 keepAliveOnce N (2b)). -/
abbrev revoke.law : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (g : Nat) (Q : KVState → IProp GF),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ revokeTok Γ id g ∗
      □ kvAu1 Γ.kv (kvOpStep (.leaseRevoke id)) Q }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Revoke"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseRevokeRespM, leaseRevokeRespMsg resp m ∗ ∃ σ : KVState, Q σ) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end laws

end leasetiming
end EtcdGrove
end Perennial
