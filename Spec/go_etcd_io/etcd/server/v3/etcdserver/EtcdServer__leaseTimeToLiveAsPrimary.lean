/-
`s.leaseTimeToLiveAsPrimary(ctx, r)`: `waitAppliedIndex`, the lessor's `Lookup` (after a fresh read if
not found), the response built, answered only within the window (`waitLeaseAckWindow`).
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Since the fork's `lease-fix4`
(etcd `5735cd0eb`, ledger 2026-12-07): the response's unknown fields empty, and its keys within the guard's
bound (`ttlKeysSmall`), or `ErrRequestTooLarge`. Lean-first; vocabulary `InvLeasePrimary.lean`, `TtlKeys.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TtlKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.lease.RdPoolB
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse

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

/-- **`s.leaseTimeToLiveAsPrimary(ctx, r)`** (`leaseTimeToLive` on the leader, the lease handler's
`timeToLive`), any goroutine, at the server's views (`waitAppliedIndex`'s), the server's lessor of `γl`
with its reader handle (`lessorRdPoolB`: the pool and its bound) and level token, the caller's context, a reader slot of the read loop's lock and the
request `r` (read): the resources given back, and either no error and a response it built (owned, as
`leaseTimeToLive.spec`'s leader arm: its header, its `ID` the request's, no unknown fields, its keys'
slices, their bytes within `ttlKeysSmall`), or a non-nil error the gRPC layer can take. At the caller's lower bound `m`
of the lessor's history, the response's `GrantedTTL` is the lease's TTL at an index `≥ m` (`Lookup` runs after the call
begins, and a lease's `ttl` is written only before it enters the map), and `ErrLeaseNotFound` means that the lease is
absent from `m` on (`Lookup` returned `nil`). -/
abbrev EtcdServer.leaseTimeToLiveAsPrimary.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName) (et tm : w64)
    (w : Bool) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗ srvLessorRd s γl ∗ lease.lessorRdPoolB γl ∗ levelTok lease.lessorLvl ∗
      leaseCtx w ctx cd ∗ lease.lessorLb γl m ∗
      srvReadReader s γr ∗ r ↦{dq} v }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseTimeToLiveAsPrimary")) (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); leaseCtx w ctx cd ∗ srvReadReader s γr ∗
      levelTok lease.lessorLvl ∗ r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ x : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ x ∗
          ⌜x.Header' ≠ null⌝ ∗ ⌜x.ID' = v.ID'⌝ ∗
          (∃ hv : etcdserverpb.ResponseHeader, x.Header' ↦ hv ∗ hv.unknownFields' ↦* ([] : List w8)) ∗
          x.unknownFields' ↦* ([] : List w8) ∗
          (∃ (kbs : List GoSlice) (kss : List (List w8)), x.Keys' ↦* kbs ∗
            ([∗list] kb;k ∈ kbs;kss, kb ↦* k) ∗ ⌜ttlKeysSmall kss⌝) ∗
          ∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' x.GrantedTTL') ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
          □ (∀ e : GoInterfaceOk,
              globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
              errIsTrue err (GoInterface.ok e) -∗ lease.leaseAbsentFrom γl m v.ID'))) }}

end spec

end EtcdGrove
end Perennial
