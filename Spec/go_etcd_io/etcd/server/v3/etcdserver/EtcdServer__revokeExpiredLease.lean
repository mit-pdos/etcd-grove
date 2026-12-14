/-
`s.revokeExpiredLease(ctx, lid)`: unless demoted, the lease looked up and, if still expired, a
revocation tagged with the claim (`LeaseRevokeClaim`) proposed (`raftRequest`).
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.context.ReqKeys
public import Proof.context.LibKeys

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.revokeExpiredLease(ctx, lid)`** (`revokeExpiredLeases`' inner goroutines), at the proposer's
view (`isServerReqM`), the server's claim fields and lessor (`lessorOk`: `Lookup`, and `Remaining` of the
lease found, borrow with the thread's level-0 token, `levelTok 0`, all the function uses of its token: ledger
2026-12-08, ruling (4) corrected), and what `raftRequest` takes (as `LeaseRevoke.spec`'s: a reader
slot of `leadTimeMu`, the auth store's reader resource, an id credential, the context's facts), in a
cluster that revokes leases (`srvRevokesLeases`) with auth off (ledger 2026-12-07: the revocation goes
through `reqPropOk`'s revocation form; the caller, `revokeExpiredLeases`, runs at auth off): some error,
the resources given back; a non-nil one the gRPC layer can take. -/
abbrev EtcdServer.revokeExpiredLease.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (lg on : Bool) (l : GoInterface) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) (lid : w64) (NX : Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜srvRevokesLeases E ρ ∧ ρ.kv.au = false⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ srvLeaseClaimInv s E.γcl ρ.kv (mvcc.api.mvccLeases E.γ) ∗ srvLessorAddr s ↦□ l ∗
      lessorOk ρ.kv lg on l NX ∗ srvLeadTimeReader s ∗ E.RD ∗ □ (|==> idCred ρ.ids 1) ∗ levelTok 0 ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗
      context.startTimeOk ctx }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"revokeExpiredLease")) (Val #(GoInterface.ok ctx))) (Val #lid))
  {{ (err : GoInterface), RET #err; srvLeadTimeReader s ∗ E.RD ∗ levelTok 0 ∗
      (⌜err = GoInterface.nil⌝ ∨ (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err)) }}

end spec

end EtcdGrove
end Perennial
