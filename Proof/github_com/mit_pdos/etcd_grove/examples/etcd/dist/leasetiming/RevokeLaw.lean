/-
Lean-first (no Rocq counterpart).

**`revoke.law` from `Lease_RevokeLive_dist.spec`** (#90 D3, 2026-12-11; ledger "2026-12-11 D3", (2b)): the law
(`ClientLaws.lean`) is the client's auth-off revocable `Revoke` spec, the caller's revoke right `revokeTok Γ id g` its
`revokeTokK Γ.kv id` (`revoke_law_holds`; #90 keepAliveOnce N (2b): until then the spec took no right and the law's was
dropped). The law's `g` records that the caller's grant is the id's live one when the revocation applies (at
`.revocable` an id is granted once, `kvGrantIds_nodup`), which the spec does not need. As `GrantLaw.lean`'s `grantPromise_law_holds`: defs tier (no linked result); the workload's linking passes
`Lease_RevokeLive_dist.wp_proof`.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClientLaws
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseRevokeLiveDist

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client Clock go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.view

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

/-- **`revoke.law` holds of the auth-off revocable `Revoke`** (`Lease_RevokeLive_dist.spec`): the same call and post,
the caller's revoke right passed as the spec's (`revokeTok Γ id g = revokeTokK Γ.kv id`). -/
theorem revoke_law_holds (wp_RL : Lease_RevokeLive_dist.spec (GF := GF) (hG := hG)) :
    revoke.law (GF := GF) (hG := hG) := by
  intro π cl lp eps V Γ M ctx cd id g Q hlm hauth hinj
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, Htk, #HQ⟩ HΦ
  wp_apply (wp_RL cl lp eps V Γ M ctx cd id Q hlm hauth hinj) $$ [$Hlt Htk] as %resp %err Hpost
  · iframe #
    iunfold revokeTok at Htk
    iexact Htk
  iapply HΦ
  iexact Hpost

end law

end leasetiming
end EtcdGrove
end Perennial
