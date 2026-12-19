/-
`(*lessor).Revoke(ctx, id)` at member `mid`, auth on, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`; proved 2026-12-19 (#98), formerly an interim trust-boundary axiom until #24's S2
client side: `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/LeaseRevokeOnDist.lean`). Moved from the drafts of `AuthViewDist.lean`, whose definitions it is
written in. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Perennial.Proof.CallerSupplied

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Lease_RevokeOn_dist`: `(*lessor).Revoke(ctx, id)` at member `mid`, auth on** (mirrors
`client.client_lease_revoke_on`: a write through raft, so its update is persistent (`writeAuD`), its
success the result `Q σ` and the grant of `irrLeaseRevoke id` at the history (`writeCheckedD`: the
apply-time `checkLeasePuts`, write permission on every attached key, or an admin), and member `mid`'s
`requireAuthInfo` (`leaseCheckD … True`) at its published index at least `n₀`).

On success, `σ` is the state at this Revoke's own linearization point, immediately
before it applies. The lease belongs to that same state's table and `Q` refers
to that state. A missing lease produces ErrLeaseNotFound (#89, 7736452605).

**Strengthened before approval** (F7 S5, 2026-11-26, the lead's approval #50 06:35Z; needs a fresh review): `leaseCheckD`'s binding is `P = some info.Username'` (`requireAuthInfo`'s condition: a nil `AuthInfo` is refused with auth on), no longer `userOk P`, which admitted the empty user and so made the check vacuous for an anonymous principal (`f7-c.md`).

Proved 2026-12-19 over the client's generic spec (#98); until then an interim trust-boundary axiom (F7, the lead's approval #50 2026-11-26T06:08Z;
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/LeaseRevokeOnDist.lean`). Reviews (`notes/axiom-review/`): `f7-c.md` (`d946f6cbda`: NEEDS-FIX (F1); F1 the member names bound to `Γ.au`, F2 the lessor name `Γ.ls mid` tied by Serve), then `f7-rerev-c.md` (`6d9d9fd662`): SOUND given the proposed Serve, adopted as `Serve_dist` (`f7-combined.md`, F7 step 3 `eb138f6f8c`). Unchanged since (`f7-changed-since-review.md`).
The caller's rep (`leaseUserAt cl lp ep V Γ mid cfg`) is marked `callerSupplied` per coordinator-E's ruling (i) (etcd-grove#94 7757790827, `notes/axiom-review/pindist.md` "(i)"; 2026-12-16): the identity, so the meaning is unchanged; the pin gate reports the interface methods inside it as caller-supplied (`cs`). -/
abbrev Lease_RevokeOn_dist.spec : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames)
    (L₀ : List EntryModel) (n₀ : Nat)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (id : w64)
    (Q : KVState → IProp GF),
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  Γ.auth = true → Γ.kv.lm = .revocable → γR.raft.log = Γ.kv.rlog → outTokOk (principalOf cfg) om →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      callerSupplied (leaseUserAt cl lp ep V Γ mid cfg) ∗ metadata.outMD ctx om ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗
      srvReqLogLb γR L₀ ∗ auth.authPubLbM (.on (Γ.au mid)) n₀ ∗
      writeAuD Γ.kv (principalOf cfg) (.leaseRevoke id) L₀ Q }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Revoke"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseRevokeRespM, leaseRevokeRespMsg resp m ∗
        (∃ σ : KVState, ⌜id ∈ σ.leases.ids⌝ ∗ Q σ) ∗
        writeCheckedD [ep] Γ γR (principalOf cfg) (irrLeaseRevoke id) L₀ ∗
        ∃ n : Nat, ⌜n₀ ≤ n⌝ ∗ auth.authPubLbM (.on (Γ.au mid)) n ∗
          leaseCheckD (Γ.au mid) (principalOf cfg) n (fun _ => iprop(True))) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial
