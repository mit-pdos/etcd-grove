/-
Lean-first (no Rocq counterpart).

**The lease-timing workload's client-call laws** (etcd-grove#90 S5 stage C, `notes/lease-timing-scw-proof.md`, "The
node side"): the lease calls of the cache machine, each a Hoare triple shaped like a callee spec, stated as
`abbrev <name>.law : Prop`. The workload's proofs take them as hypotheses (CLAUDE.md, "Import tiers: a proof takes
a linked lemma as a law"), so they do not wait on the server-side changes that will prove them. The texts are the
ledger's (`notes/specs-only/ledger.md`, "2026-12-07: the `Serve_dist`-cone lease change set", changes (2) and (3)
and decision 1, and the 2026-12-06 entry below it):

- `grantPromise.law`: `Lease_GrantLive_dist.spec` with the caller's choice `oτ` (change (3)) and the minted revoke
  right (decision 1);
- `keepAliveOnce.law`: `(*lessor).KeepAliveOnce` at the view (the 2026-12-06 entry's text with decision 1);
- `revoke.law`: `Lease_RevokeLive_dist` with `R := revokeTok Γ id`, consumed (change (2)).

Not here (stopped, #90: with auth off at `.revocable` no client KV update is satisfiable today): the leased
`txn.Commit` (law (a)) and the `own/k` law (law (e)).

`validUntil`, `promiseUntil`, `revokeTok` (`LeaseValidUntil.lean`) stay abstract: the workload's proofs use only
their names and `revokeTok_exclusive`.

Defs tier (no proof).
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
variable [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- Real time has reached `τ0`, if the caller chose one: `True` at `none`. -/
def realTimeLbO : Option Rat → IProp GF
  | none => iprop(True)
  | some τ0 => realTimeLb τ0

instance realTimeLbO_persistent (oτ : Option Rat) : Persistent (realTimeLbO (GF := GF) oτ) := by
  cases oτ <;> unfold realTimeLbO <;> infer_instance

/-- **(b) `(*lessor).Grant(ctx, ttl)` with the promise and the minted revoke right** (`Lease_GrantLive_dist.spec`
extended per the ledger's change (3) and decision 1). The caller chooses `oτ`: at `some τ0` it holds `realTimeLb τ0`
(it read its clock before sending), and the reply's lease is promised until `promiseUntil τ0 m.ttl`; at `none` the
post is `Lease_GrantLive_dist.spec`'s plus the right. Success mints `revokeTok Γ m.id`: sound only if no lease id is
granted twice by the cluster, a premise of the server side (open, `notes/lease-timing-scw-proof.md`). -/
abbrev grantPromise.law : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ttl : w64) (oτ : Option Rat),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ realTimeLbO oτ }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Grant"))
      (Val #(GoInterface.ok ctx))) (Val #ttl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseGrantRespM,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" resp ↦□ m.id ∗
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"TTL" resp ↦□ m.ttl ∗
        ⌜m.id ≠ W64 0⌝ ∗ (∃ mid : w64, ⌜M mid⌝ ∗ ∃ (i : Nat) (l : Loc),
          lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id ttl) ∗
        (∀ τ0 : Rat, ⌜oτ = some τ0⌝ -∗ validUntil Γ m.id (promiseUntil τ0 m.ttl)) ∗
        revokeTok Γ m.id) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-- **(c) `(*lessor).KeepAliveOnce(ctx, L)` at the view** (the ledger's 2026-12-06 text, with decision 1). The caller
read its clock before sending (`realTimeLb τ0`). Go's `KeepAliveOnce` retries until a reply or a halting error, and
turns a reply of TTL `≤ 0` into `ErrLeaseNotFound` with the reply. So: a reply of TTL `t > 0`, no error, and lease `L`
promised until `promiseUntil τ0 t`; or a reply of TTL `t ≤ 0` with an error, and, for a client holding `L`'s revoke
right (so no client revoked `L`), every promise of `L` has passed; or an error and no reply. The wand consumes the
right, as the ledger's text; the workload drops ownership there anyway. -/
abbrev keepAliveOnce.law : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (L : w64) (τ0 : Rat),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ realTimeLb τ0 }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"KeepAliveOnce"))
      (Val #(GoInterface.ok ctx))) (Val #L))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜resp ≠ null⌝ ∗ ∃ t : w64,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseKeepAliveResponse go!"TTL" resp ↦□ t ∗
        ((⌜err = GoInterface.nil ∧ 0 < sint.Z t⌝ ∗ validUntil Γ L (promiseUntil τ0 t)) ∨
         (⌜err ≠ GoInterface.nil ∧ sint.Z t ≤ 0⌝ ∗
           (revokeTok Γ L -∗ □ ∀ X : Rat, validUntil Γ L X -∗ realTimeLb X)))) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-- **(d) `(*lessor).Revoke(ctx, id)`, auth off, revocable mode** (the ledger's proposed `Lease_RevokeLive_dist`, change
(2), with `R := revokeTok Γ id`): the caller's update of the KV by the revocation (`kvAu1`, boxed: the client may send
it more than once), and lease `id`'s revoke right, consumed (the right goes with the revocation). `nil` and the reply,
and the update's result at the state it fired at; or an error and no reply. A client revoking a lease it did not grant
(Go allows it; no workload of ours does) is outside what this law covers: it holds no right to give. The KV update in the
pre is the blocked part (#90: no client KV update is satisfiable at auth off/`.revocable` today); the workload's
`release` takes it from its caller. -/
abbrev revoke.law : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (Q : KVState → IProp GF),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ revokeTok Γ id ∗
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
