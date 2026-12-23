/-
`s.DeleteRange(ctx, r)` (`v3_server.go`): a delete through raft and the apply thread. Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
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

/-- **`s.DeleteRange(ctx, r)`**, **in the environment's auth mode** (`E.authOn`; `Put.spec`'s,
the auth-mode merge's step 5): the delete's permission `deletePermitM` (off, its range end not
`[0]` and the client's update fired at most once; on, also the key and range end of the permission
cache's shape, the update told its grant); success, the apply package's answer to the wire request
`rq'` (`deleteOutcomeIs`), its result `Q` at the log the entry met, with auth on the header bound
to the context and the grant at the committed log before the entry; failure, the apply's error (at the auth setting `false` no auth store's, `kvApplyErrAt`: hServe G3′,
2026-12-12, ledger of that date) or the proposal's. Its clients take it at `E.authOn` (the auth component's stage 4 deleted the two
modes' former specs). (#81 D12kv, 2026-12-05, ledger of that date) On success, also the reply's runtime cells
(`txn.delRangeRespRt`, `apply.deleteAnswerIs`'s), as `Put.spec`'s.
The request's encoded size is below `EtcdPb.reqSizeMax` (`delRangeReqMarshalOk`, 2026-12-23, #91): a real restriction, not a vacuous
one. `proto.Marshal` allocates that size, and Go's `make` panics from `2 ^ 48` bytes on; this says nothing about a call with a
larger request, which Go accepts. It excludes no request that arrives through gRPC (`grpcMsgMax`). -/
abbrev EtcdServer.DeleteRange.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (r : Loc) (op : OpFull) (Q : KVState → IProp GF)
    (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗
      context.startTimeOk ctx ∗
      txn.deleteRangeRequestIsU r op ∗ delRangeReqMarshalOk r op ∗
      -- (FIT (A), #81 7457510385) the cluster's workload `wl` (auth off: its pin; on: `none`), the delete within it
      kvWlIsM ρ.kv.au ρ.kv wl ∗ ⌜KVOp.inWO wl (.deleteRange op)⌝ ∗
      deletePermitM ρ.kv.au ρ.raft ρ.kv (hdrBoundM true s E tok) op Q ∗ srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"DeleteRange"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel) (op' : OpFull)
          (x x' : apply.ApplyKV) (o : apply.Outcome) (skip : Bool),
          ⌜rq' = apply.withHeader (irrDeleteRange op) hm ∧ rq'.deleteRange = some op' ∧
            op' = op ∧
            apply.applyStep rq' true x x' (.dispatched o skip) ∧ (∃ log', o = .applied log' false) ∧
            F <+: x.log⌝ ∗
          apply.deleteOutcomeIs x.log op' resp GoInterface.nil o ∗
          apply.appliedHdr x.log (structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp) ∗
          txn.delRangeRespRt resp (if op'.base.prevKV then rangeIn (mvcc.stateAfter x.log) op' else []) ∗
          srvApi.kvLogLb E.γs x'.log ∗ revMinted E x.log x'.log ∗ appliedWit ρ.rd x'.log ∗
          E.Nx x'.log ∗
          ⧖ (mvcc.logCh x'.log) ∗ ⌜mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63⌝ ∗
          (∃ lt, ⌜ρ.kv.lm = .none → lt = []⌝ ∗ Q (kvStateOf x.log lt)) ∗ hdrBoundM ρ.kv.au s E tok hm ∗
          □ (⌜ρ.kv.au = true⌝ → ∃ L, ⌜grantedAt ρ.kv rq' L⌝ ∗ pubAfterM true E ρ rq' L)) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
         ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
            ⌜rq' = apply.withHeader (irrDeleteRange op) hm⌝ ∗ appliedErr E rq' F err ∗
            hdrBoundM ρ.kv.au s E tok hm ∗ kvApplyErrAt ρ.kv.au err) ∨
          (propFailIs E.authMode err ∗ srvMaybeDeposited ρ (irrDeleteRange op))))) }}

end spec

end EtcdGrove
end Perennial
