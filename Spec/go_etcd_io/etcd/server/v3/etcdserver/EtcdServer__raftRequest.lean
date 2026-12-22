/-
`s.raftRequest(ctx, r)` (`v3_server.go`): the request's response, or the apply's error. Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.context.ReqKeys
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

/-- `s.raftRequest(ctx, r)` (as `processInternalRaftRequestOnce`): success, the apply thread's
answer to `rq'` (`appliedOk`: dispatched, the apply package's response, no error); failure, no
response and an error (2026-10-14, unit C2a: the success with the result's witness at `ρ.rd`,
`appliedWit`): the apply's (`appliedErr`), or `processInternalRaftRequestOnce`'s (the
proposal, if made, deposited). Unit W-M3: the update's committed log `L` is the raft prefix whose
model is the log `lb` the entry met (`appliedOk`'s `x.log`), and the log after is certified.

**In the environment's auth mode** (the auth-mode merge's step 5, 2026-10-29: one spec,
the mode `E.authOn`; the mode-off form, `specOff`, is a
corollary in `ModeSpecs.lean`). The mode views (the auth plan's E3b, 2026-10-26; `ReqOn.lean`): over
`processInternalRaftRequestOnce.spec`; the success post at the committed prefix `L` before the
entry, with what the proposer learns of the model there (`appliedOkM`, `modelOutM`: in the mode `on`
the auth state the entry met and the auth layer's verdict the model's grant there, its outcome
lease-exact at the model's table). (Sweep repairs 1,
B2, 2026-11-08) The context's start time is a time (`context.startTimeOk`: what the result's
`Value(StartTimeKey{})` is type-asserted from). (Auth-mediation M4, 2026-11-21) The apply's error
in the mode (`appliedErrM`): at the committed prefix before the entry, with the outcome and, with
auth on, its admin tie (an admin request refused at apply names why); (kvscw P3, #84, 2026-12-05)
with the proposal's result at that prefix (`□ Qh hm L`, inside `appliedErrM`), as on success.
(kvscw P2) A failure before the apply says which error (`propErrIs`: never the apply's
`errors.ErrKeyNotFound`), and gives the permission back if it is the auth store's (`propFailRestIs`: any other). -/
abbrev EtcdServer.raftRequest.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (p : Loc) (rq : apply.IRRModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (P : IProp GF) (F : mvcc.Log),
  rq.id = W64 0 →
  -- (2026-10-31) the request within protobuf's recursion limit (`proto.MarshalIRR`'s premise: a
  -- deeper one would be proposed and panic every member's apply,
  -- `issues/etcd-txn-nested-depth-apply-panic.md`)
  apply.irrDepthOk rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗ irrNoHdrIs p rq ∗
      -- the caller's permission, or, kept until the proposal, `P`, given back if nothing was proposed
      (P ∧ reqPropOkMC ρ.kv.au ρ.raft ρ.kv (hdrBoundM true s E tok) rq Qh) ∗
      (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"raftRequest"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (resp err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel)
          (L : List EntryModel),
          ⌜rq' = apply.withHeader rq hm⌝ ∗ srvRLogLb ρ.raft L ∗
          appliedOkM ρ.kv.au E ρ rq' F resp L ∗ pubAfterM ρ.kv.au E ρ rq' L ∗ □ Qh hm L ∗
          hdrBoundM ρ.kv.au s E tok hm) ∨
       (⌜resp = GoInterface.nil ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
         ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
            ⌜rq' = apply.withHeader rq hm⌝ ∗ appliedErrM ρ.kv.au E ρ rq' F err (Qh hm) ∗
            hdrBoundM ρ.kv.au s E tok hm) ∨
          (propErrIs err ∗ propFailIs E.authMode err ∗ srvMaybeDeposited ρ rq ∗
            □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False) ∗
            (propFailRestIs err ∨ P))))) }}

end spec

end EtcdGrove
end Perennial
