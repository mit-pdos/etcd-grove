/-
**Interim trust-boundary axiom: the client-level lease spec at a lease-timing cluster view** (#90 S5 stage C;
`Spec/.../dist/leasetiming/LeaseClient.lean`; ledger 2026-12-06, decision pending). At an auth-off view `Γ` in
revocable lease mode with distinct lessor names (class T's), some lease interface `I` meets `LtLease.spec`, and
every client `New` made of endpoints each serving a member of `Γ` is a client of it (`I.cliOk`). Discharged by
S5 stage B (`notes/lease-timing-s5.md` §10): the lessor's promises (a grant or renewal at the leader answers a
TTL no longer than the time to its expiry on the leader's clock, which drifts by at most `ρ`), `Renew`'s wait
for a pending revoke, the fork's stale-leader fixes. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.LeaseClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientViewDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net etcd_dist etcd_dist.view

section ax
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
axiom leaseTiming_client_interim [π : NetProtoGS] (Γ : DistView) :
  Γ.auth = false → Γ.kv.lm = .revocable → (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  ∃ I : LtLease GF, I.spec ∧
    ∀ (cl : Loc) (epsL : List GoString) (V : client.WEnv GF),
      (isNewClient cl epsL V ∗ [∗list] a ∈ epsL, ∃ mid, etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
        I.cliOk cl

end ax

end leasetiming
end EtcdGrove
end Perennial
