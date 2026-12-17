/-
`(*lessor).Revoke(ctx, id)` at member `mid`, auth on, at the cluster view: an interim trust-boundary axiom (F7, `notes/etcd-dist-f7.md`;
`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client side,
which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseRevokeOnDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **INTERIM: `Lease_RevokeOn_dist`** (`(*lessor).Revoke(ctx, id)` at member `mid`, auth on; trust boundary until #24's S2 client side; the statement and its
mirror are in the spec's docstring). What it asserts of clientv3 v3.6, grpc-go v1.84 (the model) and an auth-on
etcd member over the net extension.

**Why it is an axiom** (the standing rule's order): the real Go is translated and in one
process its in-process counterpart (the spec's docstring names it) is proved over `Invoke`'s registration; across
machines the call goes through grpc's `Invoke` over the net extension, where no proof establishes the protocols of
any bytes. Since #84 part 2 AO3 `etcdSvc`'s auth-on entry for this method is defined (`etcdSvcOn`,
`SvcOnDefs.lean`), and AO2's `_D` lemma derives this axiom's post from it given the token's binding in the
requested log (`tokAttV`), which only an `Authenticate` entry would give (`notes/axiom-review/p2-AO3.md` §5,
follow-up (a)); what is missing besides is the client side's proof over the transport (`Invoke` over the net
extension, reading the entry off the address's table). A Go model with the same behaviour is the grpc model
itself (the same gap).

**Why it is true.** It is the in-process contract with the registration replaced by the address facts of the view
(`servedBy`/`etcdAddrAt`: a success is answered only by `Serve_dist` at the member named), the token's binding
replaced by the principal of the client's configuration (`principalOf`, `userOk`), member-local facts at the member's
own names `Γ.au mid`/`Γ.ls mid`, which `Serve_dist`'s auth-on premise (`memberUpOnL`) ties to the member's exclusive
resources, and an error arm that claims nothing (an invalid or expired token, a token another member has not yet
applied, a permission refusal, a timeout or partition all return `err ≠ nil`).

**The source's auth-off conjunct** (#90, ledger 2026-12-08; #84 7581831110: `etc/dist-axiom-diff-allow.txt`) the source
has, and this copy has not: `client_lease_revoke_on`'s `□ (⌜E.authOn = false⌝ → kvAu1 ρ.kv (kvOpStep (.leaseRevoke id)) Q)`. The sources' auth-off conjunct is `⌜false⌝ → _` on the dist copies' domain
(`Γ.auth = true`, from `Serve_dist`'s auth-on premise), so each copy is no stronger than its source where it applies.

**Reviews** (`notes/axiom-review/`): `f7-c.md` (`d946f6cbda`: NEEDS-FIX (F1); F1 the member names bound to `Γ.au`, F2 the lessor name `Γ.ls mid` tied by Serve), then `f7-rerev-c.md` (`6d9d9fd662`): SOUND given the proposed Serve, adopted as `Serve_dist` (`f7-combined.md`, F7 step 3 `eb138f6f8c`). In #89 (7736452605), success also carries membership before the revoke. The server and client projections are `etcdLeaseRevokeSpecVOn_M` and `etcdLeaseRevokeSpecVOn_D`.

Retired by #24's S2 client side (`etcdSvc` defined, `Invoke` over the net model). The statement does not
change. -/
axiom Lease_RevokeOn_dist.wp_proof : Lease_RevokeOn_dist.spec (GF := GF) (hG := hG)

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
