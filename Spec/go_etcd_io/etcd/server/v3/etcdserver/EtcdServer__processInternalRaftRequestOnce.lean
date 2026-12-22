/-
`s.processInternalRaftRequestOnce(ctx, r)` (`v3_server.go`): propose the request through raft
and wait for the apply thread's result. Lean-first (no Rocq counterpart); see `InvProposer.lean`,
`InvRequest.lean`.
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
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

/-- **The handoff.** `s.processInternalRaftRequestOnce(ctx, r)`, any goroutine, at a context, for
a request `r` holding `rq` but for its header (which it sets: the fresh id `Next` returns, the
auth info's user name and revision), with no `ID` (the server's requests have none; `Apply` takes
the header's), one id credit, a reader slot of `s.leadTimeMu` and (2026-10-14, unit A2) the auth store's reader
resource `E.RD` (`AuthInfoFromCtx`):
* success (`err = nil`): `res` is the apply thread's result of applying `rq'`, the request the
  proposed data decode to (`rq` with its header, `proto.MarshalIRR`; until N1b-4 up to the model's
  `[0]` range ends):
  `resultIs E rq' res` (the apply package's `applyStep` and `applyResultIs` at the KV state the
  entry met, and mvcc's certificate of the log after; 2026-10-14, unit C2a: `resultIsW E ρ.rd`, with
  the witness that the log after is applied through an index of the committed log, `appliedWit`);
  and (2026-10-14, unit T1) the result `Qr` of the proposal's update at a committed log (`reqPropOk
  ρ.kv rq Qr`: the request has no KV write, `Qr` trivial; or, since 2026-10-15 (unit T2), it is a
  plain write, a put, a delete or a transaction, with its client's update over the whole state,
  `Qr L` the client's `□ Q` at the state of `L`'s model): `□ Qr L` of the committed log `L` before
  the entry the result is of, whose model is the log `lb` the entry met (unit W-M3: the result's
  `y.log`, so the update's state is the write's);
* failure: no result, an error the gRPC layer can take (`applyErrIs`: in an error tree, a safe map
  key, with a message; 2026-10-12, unit 3a), and the proposal, if made, deposited (`srvMaybeDeposited`: it may
  still be applied: the request limit, the auth store's error, the marshal's error, the size
  limit come before the proposal; `Propose`'s error, the context's (`parseProposeCtxErr`) and the
  server's stop (`ErrStopped`) after it); (#84 (ii) S1, 2026-12-05) that error identified (`propFailIs`),
  the permission given back if it is the auth store's (2026-12-22: nothing was proposed; `propFailRestIs`: any other), and which error (`propErrIs`: kvscw P2, #84, 2026-12-05), never the apply's `errors.ErrKeyNotFound`.

**In the environment's auth mode** (the auth-mode merge's step 5, 2026-10-29: one spec,
the mode `E.authOn`; the mode-off form, `specOff`, is a
corollary in `ModeSpecs.lean`). The mode views (the auth plan's E3b, 2026-10-26; `ReqOn.lean`): `spec`'s,
with the proposer's view of the server, the wait's results and the KV model of the mode
(`isServerReqM`; the applied result `resPostM`: in the mode `on` with the auth state the entry met
and the auth layer's verdict the model's grant there, the outcome lease-exact at the model's table,
`authTie`), and the proposal's permission at the header the server stamps
(`reqPropOkMC`, `reqPropOkM` with its binding's conversion, #92 7730059901: in the mode `on` the check reads the request's principal, which the server fills in
from the context before it proposes; the result `Qh hm` is at that header `hm`, the one the post
names); (E3t, 2026-10-27) with auth on, the auth state after the entry published (`pubAfterM`);
(E3zb, 2026-10-28) with auth on, the stamped header's user bound to the context (`hdrBoundM`: the
store's `AuthInfoFromCtx` reads the context's token, `srvAuthBound` in `isServerReqM true`). At
`on = false` it is `spec` (`EtcdServer.processInternalRaftRequestOnce.wp_proof` is
derived from it, a constant `Qh`). -/
abbrev EtcdServer.processInternalRaftRequestOnce.spec : Prop :=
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
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗ irrNoHdrIs p rq ∗
      -- the caller's permission, or, kept until the proposal, `P`, given back if nothing was proposed
      (P ∧ reqPropOkMC ρ.kv.au ρ.raft ρ.kv (hdrBoundM true s E tok) rq Qh) ∗
      (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"processInternalRaftRequestOnce"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (res : Loc) (err : GoInterface), RET (PairV #res #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
          ⌜rq' = apply.withHeader rq hm⌝ ∗ apply.resTrace res ∗
          ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ resPostM ρ.kv.au E ρ rq' F res L ∗
            pubAfterM ρ.kv.au E ρ rq' L ∗ □ Qh hm L ∗ hdrBoundM ρ.kv.au s E tok hm) ∨
       (⌜res = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ propErrIs err ∗ propFailIs E.authMode err ∗ srvMaybeDeposited ρ rq ∗
         □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False) ∗
         (propFailRestIs err ∨ P))) }}


end spec

end EtcdGrove
end Perennial
