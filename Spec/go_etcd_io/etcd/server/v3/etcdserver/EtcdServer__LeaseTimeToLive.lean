/-
`s.LeaseTimeToLive(ctx, r)` (`v3_server.go`): the lease `TimeToLive` row. Lean-first (no Rocq counterpart); the lease-read plan
(`notes/lease-read-plan.md`, 2026-10-31), vocabulary `LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.context.LibKeys
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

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

/-- **`s.LeaseTimeToLive(ctx, r)`**, any goroutine, at a context, with the server's facts
(`leaseTimeToLive`'s), the key check's resources (`checkLeaseTimeToLive.spec`'s: the auth store and
lessor at lower bounds `n`, `m`, their readers, the level-0 token of the lessor's and the leases'
leveled pools, `levelTok lease.lessorLvl`, also `leaseTimeToLive`'s), reading `r`: on `nil`,
`leaseTimeToLive`'s response (owned, with its header owned), the request authenticated (`authedOutB`:
`requireAuthInfo`'s) and, if it asks for the keys (`r.Keys`), auth disabled at a state no older than
`n`, or its principal an admin at one or allowed to read every key of the lease `r.ID` at a lessor
index no older than `m` (`leaseKeysVerdictFrom`; none if the lease was not live there); on an error,
no response and an error the gRPC layer can take. (F7 fork, 2026-11-26, SPECULATIVE: the fork `d26dd5da6`
closes the margin `issues/etcd-lease-timetolive-keys-toctou.md` described, the keys it checked not being the keys
it returns) With `r.Keys`, the success arm also owns the response's keys (`w.Keys' ↦* kbs`, their bytes `ks`) and
carries the second check's verdict on exactly those keys (`checkLeaseTimeToLiveKeys`, after `leaseTimeToLive`):
auth disabled at a state no older than `n`, or the principal (bound to the token) an admin at one or allowed to
read (`IsRangePermitted(k, [])`) every returned key at one. The first verdict (`leaseKeysVerdictFrom`, the keys
of the local lessor's lookup) stays. The revision re-check
(`ErrAuthOldRevision` unless the auth revision is still the check's) is not stated
(`checkLeaseRenew.spec`'s margin). Under the deployment premise `leasePeersOk`
(`leaseTimeToLive`'s). **What the answer says of the lessor `γl`** at the lower bound `m`, under the
lease-TTL row (`leaseTTLRow s γl`): `leaseTimeToLive`'s (the lease-expiry plan's E3, 2026-11-05): a
response's `GrantedTTL` is the lease's TTL at an index `≥ m`, or the lease is absent from `m` on; an
error `errors.Is` finds to be `lease.ErrLeaseNotFound` (`errIsTrue`) means it is absent from `m` on.
The wrapper's own errors (`requireAuthInfo`'s, `checkLeaseTimeToLive`'s, `auth.ErrAuthOldRevision`)
are auth package error variables, leaves holding errors other than `ErrLeaseNotFound`'s, for which
`errIsTrue` is false (`authErrVarIs_not_leaseNotFound`). (Auth-lease S4, Freeze §4.4 F4 and §10 T1) Both
arms, with or without keys, carry the passed check relative to `n` (`leaseCheckFrom … n`, its key
verdict only with keys: `requireAuthInfo.specC`'s `authedFrom` without them), the error arm at
`ErrLeaseNotFound` too: Go returns it only after the check passed. (k8s 7f-4, T-h6) The context holds nothing
at net/http's keys (`http.netCtxOk`, `leaseTimeToLive`'s). (k8s 7f-4, Addendum T-k) Its causes are
context errors or etcd's no-leader error (`v3rpc.ctxCauseOk`, `leaseTimeToLive`'s). (R-W D11, 2026-12-05, the ledger's
entry of that date) The success arm keeps what the reply's freeze needs, from `leaseTimeToLive`'s post: the response's
and its header's unknown fields (owned, at their schemas: T2) and the response's keys, owned with or without `r.Keys`
(the verdict on them only with it). -/
abbrev EtcdServer.LeaseTimeToLive.spec : Prop :=
  leasePeersOk →
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (n m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
      srvAuthAt s E ∗ srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ auth.authPubLbM E.authMode n ∗
      lease.lessorLb γl m ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗ E.RD ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ r ↦{dq} v }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); E.RD ∗
      levelTok lease.lessorLvl ∗ r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗
          (∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗ ⌜w.Header' ≠ null⌝ ∗
            ⌜w.ID' = v.ID'⌝ ∗
            (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
              ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
            (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
            □ (leaseTTLRow s γl -∗
                (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
                lease.leaseAbsentFrom γl m v.ID') ∗
            (∃ (kbs : List GoSlice) (ks : List (List w8)), w.Keys' ↦* kbs ∗
              ([∗list] kb;k ∈ kbs;ks, kb ↦* k) ∗
              (if v.Keys' then
                leaseCheckFrom (srvTLSId s) E tok n (fun info =>
                  [∗list] k ∈ ks, auth.permVerdictFrom E.authMode n info k [] .read GoInterface.nil)
               else iprop(True)))) ∗
          authedOutB s E.authMode tok GoInterface.nil ∗
          leaseCheckFrom (srvTLSId s) E tok n
            (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
              else iprop(True))) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
          □ (∀ e : GoInterfaceOk,
              globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
              errIsTrue err (GoInterface.ok e) -∗
              (leaseTTLRow s γl -∗ lease.leaseAbsentFrom γl m v.ID') ∗
              authedOutB s E.authMode tok GoInterface.nil ∗
              leaseCheckFrom (srvTLSId s) E tok n
                (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
                  else iprop(True))))) }}

/-- **`LeaseTimeToLive.spec` over `leaseTimeToLive`'s abstract assumption on the member** (narrow R1, 2026-12-21):
its triple with `leasePeersOk` replaced by the precondition `□ Pre s E` that `leaseTimeToLive.specP Pre` takes, the
rest unchanged; proved from it (`LeaseTimeToLive.wp_proofP`). -/
abbrev EtcdServer.LeaseTimeToLive.specP (Pre : Loc → apply.AEnv GF → IProp GF) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (n m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
      srvAuthAt s E ∗ srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ auth.authPubLbM E.authMode n ∗
      lease.lessorLb γl m ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗ E.RD ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ r ↦{dq} v ∗ □ Pre s E }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); E.RD ∗
      levelTok lease.lessorLvl ∗ r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗
          (∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗ ⌜w.Header' ≠ null⌝ ∗
            ⌜w.ID' = v.ID'⌝ ∗
            (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
              ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
            (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
            □ (leaseTTLRow s γl -∗
                (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
                lease.leaseAbsentFrom γl m v.ID') ∗
            (∃ (kbs : List GoSlice) (ks : List (List w8)), w.Keys' ↦* kbs ∗
              ([∗list] kb;k ∈ kbs;ks, kb ↦* k) ∗
              (if v.Keys' then
                leaseCheckFrom (srvTLSId s) E tok n (fun info =>
                  [∗list] k ∈ ks, auth.permVerdictFrom E.authMode n info k [] .read GoInterface.nil)
               else iprop(True)))) ∗
          authedOutB s E.authMode tok GoInterface.nil ∗
          leaseCheckFrom (srvTLSId s) E tok n
            (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
              else iprop(True))) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
          □ (∀ e : GoInterfaceOk,
              globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
              errIsTrue err (GoInterface.ok e) -∗
              (leaseTTLRow s γl -∗ lease.leaseAbsentFrom γl m v.ID') ∗
              authedOutB s E.authMode tok GoInterface.nil ∗
              leaseCheckFrom (srvTLSId s) E tok n
                (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
                  else iprop(True))))) }}

end spec

end EtcdGrove
end Perennial
