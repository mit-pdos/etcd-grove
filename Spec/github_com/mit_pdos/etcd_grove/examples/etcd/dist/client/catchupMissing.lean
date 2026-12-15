/-
The first member confirms a missing lease by listing after a fresh grant.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.GrantHistory

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

abbrev grantBarrierEntry : Prop :=
  ∀ (γl : GName) (γk : KVNames) req Φ,
    leaseGrantBarrierV (Gg := hG.goose_globalGS) γl γk req Φ ⊢
      etcdLeaseGrantSpecLiveV (Gg := hG.goose_globalGS) γl γk req Φ

/-- The two grant barriers use the same method and vary the prefix supplied. -/
abbrev leaseGrant.specBarrier : Prop :=
  ∀ [π : NetProtoGS] (cl : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid ttl : w64)
    (P : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  -- (#84 part 2, group L, 2026-12-04) an auth-off view (the lease calls' theorems need it)
  Γ.auth = false →
  Γ.kv.lm = .revocable →
  -- (F2 axiom review, 2026-11-26) the members' lessor names distinct (the lessor axioms' premise)
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ memberCli cl ep V Γ mid ∗ kvLeaseRight Γ.kv ∗ (⌜P = []⌝ ∨ monoListLbOwn Γ.kv.rlog P) }}
    (App (App (Val (@! client.leaseGrant)) (Val #cl)) (Val #ttl))
  {{ (r : Loc) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseGrantRespM,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" r ↦□ m.id ∗
        grantPast (Γ.ls mid) Γ.kv P m.id) ∨ ⌜err ≠ GoInterface.nil⌝) }}

abbrev catchupMissing.spec : Prop :=
  ∀ [π : NetProtoGS] (cl : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid id : w64)
    (P : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  -- (#84 part 2, group L, 2026-12-04) an auth-off view (the lease calls' theorems need it)
  Γ.auth = false →
  Γ.kv.lm = .revocable →
  -- (F2 axiom review, 2026-11-26) the members' lessor names distinct (the lessor axioms' premise)
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  id ∈ srvGrantLog P → id ∉ (kvLeases Γ.kv P).ids →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ memberCli cl ep V Γ mid ∗ kvLeaseRight Γ.kv ∗ monoListLbOwn Γ.kv.rlog P }}
    (App (App (Val (@! client.catchupMissing)) (Val #cl)) (Val #id))
  {{ (b : Bool), RET #b; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
