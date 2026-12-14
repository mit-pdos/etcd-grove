/-
`(*lessor).Grant(ctx, ttl)`, revocable lease mode, by a client of members' endpoints at another machine, at the cluster view (`notes/etcd-dist-plan.md` §18.4; an
interim trust-boundary axiom until #24's S2 client side: `Proof/.../etcd/dist/LeaseGrantLiveDist.lean`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientViewDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace view

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Lease_GrantLive_dist`: `(*lessor).Grant(ctx, ttl)` by a client of the endpoints `eps`, each
serving a member of `Γ` admitted by `M`, revocable lease mode** (mirrors `lessor.Grant.spec` at every
endpoint's registration, `etcdLeaseGrantSpecLiveV (Γ.ls mid)`, weakened to one spec for all of them,
`leaseGrantLiveM Γ M`; clientv3's `Grant` sends `ID = 0`, the filter's request). The client does not
know which endpoint's member answers (grpc's balancer picks one per attempt), so the reply's lease is
live in the lessor of SOME admitted member (`M mid`). A client of the one endpoint of member `mid`
(`leaseClientAt`) is the instance `eps := [ep]`, `M := (· = mid)` (`leaseClientAtL_of_one`): the lease
is then in `mid`'s lessor; the lease-timing workload's client of the cluster's rotated endpoints
(`clientv3.New(Rotate(eps, c))`, `membersAt`) is `M := fun _ => True` (`leaseClientAtL_of_members`).
(Generalized from one endpoint on 2026-12-07.) After P-L1 only. Its premise `(∀ a b, Γ.ls a = Γ.ls b → a = b)`
(F2 axiom review, 2026-11-26, `notes/axiom-review/f2-lease-axioms.md`; ledger 2026-11-26): the members' lessor
names distinct, so that one member's lessor facts are not another's (`LeaseLeases` reads the member's own
lessor, with no read index); the view has no member set, so the premise is over every id. `DistView.ofKV`
(`ls := fun _ => 0`) fails it; P-L1 discharges it: the start allocates a distinct lessor name per member
(`ClusterNames.ls`) and `NewServer` makes that member's lessor at exactly that name. In monotone mode the member's
start must also run it with `lease.leasesNoExpiry` (`lease.runCfg _ .mono`, through `kvCongr`'s `lm`); a run
without it is outside every closed theorem. (#90, ledger 2026-12-08) The caller hands in its lease right at
the view's KV names (`kvLeaseRight Γ.kv`, persistent: grpc may retry), as `Lease_Grant_dist.spec`'s. (#90 D3,
2026-12-11, ledger "2026-12-11 D3" (3b)) And a real-time lower bound `realTimeLbKO Γ.kv oτ` of its choice (`none`:
nothing); a success also gives the lease's grant-once token (`grantedOnceK`), its revoke right (`revokeTokK`) and, at
`oτ = some τ0`, the lease valid until `promiseUntilK τ0` of the reply's TTL (`validUntilK`). -/
abbrev Lease_GrantLive_dist.spec : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ttl : w64) (oτ : Option Nat),
  Γ.kv.lm = .revocable →
  -- (#84 part 2, group L, 2026-12-04) an auth-off view: its lease entries are defined (`etcdLeaseSvc`)
  Γ.auth = false →
  -- (F2 axiom review, 2026-11-26) the members' lessor names distinct (see the docstring)
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  -- (#90 D1 (a) P3b) at a capped cluster the cap TTL (`leaseGrantLiveM`'s, from the trusted
  -- `etcdLeaseGrantSpecLiveV`'s `leaseRightPre`)
  (Γ.kv.lt.cap = true → sint.Z ttl = 946080000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ kvLeaseRight Γ.kv ∗
      realTimeLbKO Γ.kv oτ }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Grant"))
      (Val #(GoInterface.ok ctx))) (Val #ttl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseGrantRespM,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" resp ↦□ m.id ∗
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"TTL" resp ↦□ m.ttl ∗
        ⌜m.id ≠ W64 0⌝ ∗ ∃ mid : w64, ⌜M mid⌝ ∗ ∃ (i : Nat) (l : Loc),
          lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id ttl ∗
          grantedOnceK Γ.kv m.id ∗ revokeTokK Γ.kv m.id ∗
          (∀ τ0 : Nat, ⌜oτ = some τ0⌝ -∗ validUntilK Γ.kv m.id (promiseUntilK ((τ0 : Nat) : Rat) m.ttl))) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end view
end etcd_dist
end EtcdGrove
end Perennial
