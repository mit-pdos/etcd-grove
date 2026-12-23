/-
`s.Put(ctx, r)` (`v3_server.go`): a put through raft and the apply thread. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PutWhy
public import Proof.context.LibKeys

@[expose] public section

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

/-- **`s.Put(ctx, r)`**, any goroutine, **in the environment's auth mode** (`E.authOn`; the
auth-mode merge's step 5, 2026-10-29), at a context, for a put request `r` holding `op`, with one id
credit and a reader slot of `s.leadTimeMu`, the put's permission (`putPermitM`: off, the lease `0`
and the client's update fired at most once, `kvOpAu1`; on, the key not empty, the lease `0` or the
lease mode revocable (auth-lease S3b), and the update told its grant at the client's lower bound of
the requested log, `writeGrantG`, under the binding of the header to the context): success, the apply package's answer to the put (`putOutcomeIs`, no
error: applied, `putModel`'s, at the log `x.log` the entry met) of the request with the header the
server set (`hm`), dispatched at `x` to `x'` (`applyStep`), the response header's id fields owned
(`appliedHdr`), with mvcc's certificate of the log after, the token of the revision it appended
(`revMinted`), the log after applied through an index of the committed log (`appliedWit`), and `Q`
of the state the update fired at, one at which the put's lease is not missing (auth-lease S3b D3:
the update's step committed the put, not `leaseMissing`'s identity); with auth on, the header bound to the context (`hdrBoundM`) and
the grant at the committed log `L` before the entry (`grantedAt`), the auth state after it
published (`pubAfterM`). Failure: no response and an error the gRPC layer can take
(`applyErrIs`): the apply's (`appliedErr`, at a header bound to the context with auth on), or the
proposal's (made or not; if made, deposited: it may still be applied), and which error
(`propErrIs`: kvscw P2, #84, 2026-12-05; never the apply's `errors.ErrKeyNotFound`); the apply's
error, if `errors.ErrKeyNotFound`'s at lease `0`, with `Q` at a state where the put is refused
(`putRefusedRes`: kvscw P3, the update fired there), and at the auth setting `false` no auth store's
(`kvApplyErrAt`: hServe G3′, 2026-12-12, ledger of that date). And (error reasons, 2026-12-22) why, of a
put without a lease with the deployment's auth on that failed with `ErrUserEmpty` or `ErrPermissionDenied`
(`putWhy`): the store's refusal of the caller's principal at the model's auth state after a prefix of the
requested log that extends `L₁`, a lower bound of it the caller held before the call (`[]` for a caller
with none, `srvReqLogLb_nil`). Its clients take it at
`E.authOn` (the auth component's stage 4 deleted the two modes' former specs, `specOff`/`specOn`).
(#81 D12kv, 2026-12-05, ledger of that date) On success, also the reply's runtime cells (`txn.putRespRt`: both
levels' `pbMsg`, its `PrevKv` frozen; `apply.putAnswerIs`'s), so that the handler's reply can be frozen for the
wire.
The request's encoded size is below `EtcdPb.reqSizeMax` (`putReqMarshalOk`, 2026-12-23, #91): a real restriction, not a vacuous
one. `proto.Marshal` allocates that size, and Go's `make` panics from `2 ^ 48` bytes on; this says nothing about a call with a
larger request, which Go accepts. It excludes no request that arrives through gRPC (`grpcMsgMax`). -/
abbrev EtcdServer.Put.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (r : Loc) (op : OpFull)
    (Q : KVState → IProp GF) (F : mvcc.Log) (L₁ : List EntryModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗
      txn.putRequestIsU r op ∗ putReqMarshalOk r op ∗
      -- (FIT (A) step 2, #81) the cluster's workload `wl` (auth off: its pin; on: `none`), the put within it
      kvWlIsM ρ.kv.au ρ.kv wl ∗ ⌜KVOp.inWO wl (.put op)⌝ ∗
      putPermitM ρ.kv.au ρ.raft ρ.kv (hdrBoundM true s E tok) op Q ∗ srvApi.kvLogLb E.γs F ∗
      srvReqLogLb ρ.raft L₁ }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Put"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (x x' : apply.ApplyKV)
          (o : apply.Outcome) (skip : Bool),
          ⌜apply.applyStep (apply.withHeader (irrPut op) hm) true x x' (.dispatched o skip) ∧
            (∃ log', o = .applied log' false) ∧ F <+: x.log⌝ ∗
          apply.putOutcomeIs x.log op resp GoInterface.nil o ∗
          apply.appliedHdr x.log (structFieldRef etcdserverpb.PutResponse go!"Header" resp) ∗
          txn.putRespRt resp (if op.base.prevKV then mvcc.findKey op.key (mvcc.stateAfter x.log) else none) ∗
          srvApi.kvLogLb E.γs x'.log ∗ revMinted E x.log x'.log ∗ appliedWit ρ.rd x'.log ∗
          E.Nx x'.log ∗
          ⧖ (mvcc.logCh x'.log) ∗ ⌜mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63⌝ ∗
          (∃ lt, ⌜(ρ.kv.lm = .none → lt = []) ∧
              ¬ (kvStateOf x.log lt).leaseMissing op.leaseID⌝ ∗ Q (kvStateOf x.log lt)) ∗
          hdrBoundM ρ.kv.au s E tok hm ∗
          □ (⌜ρ.kv.au = true⌝ → ∃ L, ⌜grantedAt ρ.kv (apply.withHeader (irrPut op) hm) L⌝ ∗
            pubAfterM true E ρ (apply.withHeader (irrPut op) hm) L)) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ putWhy s E ρ tok op L₁ err ∗
         ((∃ hm : apply.HeaderModel, appliedErr E (apply.withHeader (irrPut op) hm) F err ∗
            hdrBoundM ρ.kv.au s E tok hm ∗ putRefusedRes op Q err ∗ kvApplyErrAt ρ.kv.au err) ∨
          (propErrIs err ∗ propFailIs E.authMode err ∗ srvMaybeDeposited ρ (irrPut op))))) }}

end spec

end EtcdGrove
end Perennial
