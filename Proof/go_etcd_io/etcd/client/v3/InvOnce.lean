/-
**A client whose unary calls make one attempt** (#101 item 6, option 2, 2026-12-21; `notes/decisions.md` D21i (A),
re-done over D29's attempt modes): the vocabulary of `clientv3.Config{MaxUnaryRetries: 1}`, under which the retry
interceptor (`retry_interceptor.go`'s loop, `attempt < callOpts.max`) sends a call once, so an ordinary precondition
is spent by that one attempt. Lean-first (no Rocq counterpart).

- `etcdInterceptorOk1 ic`: the retry interceptor's contract (`etcdInterceptorOk`'s) for the caller's ordinary
  `▷ attemptPre …`: what an interceptor built with a retry bound of at most one gives (the proof: the
  interceptor's `max ≤ 1` case, stage (C));
- `etcdConnOnce conn addr`: a connection whose one unary interceptor meets it (persistent);
- `adminPre conn addr P`: a call's precondition, persistent (any number of attempts), or ordinary on such a connection;
- `onceClient cl`: the `*Client` `cl`'s connection is one (persistent): what `New` gives a client configured with
  `MaxUnaryRetries: 1` (stage (C)), and what the `Auth_<M>_dist.specO` forms take with an update fired at most
  once (`histAu1`).

Definitions only.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk errCellOk)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The retry interceptor's contract for one attempt** (persistent): `etcdInterceptorOk`'s, for the caller's
ordinary `▷ attemptPre conn om Spec m Φ Ψe` (spent by the call's one attempt), whatever the method, for call
options holding only scalars (`scalarOpts`: no retry option of the call's, so the call's bound is the
interceptor's, `reuseOrNewWithCallOptions`). What an interceptor whose retry bound is at most one meets
(`MaxUnaryRetries: 1`: the loop makes one attempt; a refreshed token is not resent, the loop ends). -/
def etcdInterceptorOk1 (ic : GoFunc) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (addr : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
      (inv : GoFunc) (method : GoString) (Req Rep : ProtoMsgT GF)
      (_ : grpcReqModelOf GF Req.ty = some Req) (_ : grpcRepModelOf GF Rep.ty = some Rep)
      (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg)
      (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (inp out : Loc) (opts : GoSlice)
      (vs : List GoInterface),
    {{ levelTok 0 ∗ grpcConn conn addr ics dopts clientRes ∗ grpcInvokerOk conn addr clientRes inv ∗
        isGrpcRpcsMd addr method Spec ∗
        ▷ attemptPre conn om Spec m Φ Ψe ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗
        Req.send inp m ∗ Rep.blank out ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
        ⌜scalarOpts vs ∧ Req.wireLen m < grpcMsgMax⌝ }}
      (interceptorCall ic #(GoInterface.ok ctx) #method
        #(interface.mkOk (go.GoType.PointerType Req.ty) #inp : GoInterface)
        #(interface.mkOk (go.GoType.PointerType Rep.ty) #out : GoInterface) #conn inv #opts)
    {{ (err : GoInterface), RET #err; levelTok 0 ∗ Req.send inp m ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
          (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err ∗
            ifcErrOut method addr Ψe err)) }})

instance etcdInterceptorOk1_persistent (ic : GoFunc) : Persistent (etcdInterceptorOk1 (GF := GF) ic) := by
  unfold etcdInterceptorOk1; infer_instance

/-- **A connection whose calls make one attempt** (persistent): grpc's connection to `addr` with one unary
interceptor, which meets the one-attempt contract (`etcdInterceptorOk1`). -/
def etcdConnOnce (conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ ic : GoFunc, grpcConn conn addr [ic] [] clientRes ∗ etcdInterceptorOk1 ic)

instance etcdConnOnce_persistent (conn : Loc) (addr : List GoString) :
    Persistent (etcdConnOnce (GF := GF) conn addr) := by
  unfold etcdConnOnce; infer_instance

/-- **An admin call's precondition on the connection `conn`**: persistent (any number of attempts), or
ordinary on a one-attempt connection (`etcdConnOnce`). -/
def adminPre (conn : Loc) (addr : List GoString) (P : IProp GF) : IProp GF :=
  iprop(□ ▷ P ∨ (▷ P ∗ etcdConnOnce conn addr))

/-- A persistent precondition is one. -/
theorem adminPre_box (conn : Loc) (addr : List GoString) (P : IProp GF) :
    (□ ▷ P : IProp GF) ⊢ adminPre conn addr P := by
  unfold adminPre
  exact BI.or_intro_l

/-- **The `*Client` `cl` makes one attempt per unary call** (persistent): its connection (the `conn` field,
`clientKVAt`'s) is a one-attempt connection to some endpoints. -/
def onceClient (cl : Loc) : IProp GF :=
  iprop(∃ (conn : Loc) (addr : List GoString),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"conn" cl ↦□ conn ∗ etcdConnOnce conn addr)

instance onceClient_persistent (cl : Loc) : Persistent (onceClient (GF := GF) cl) := by
  unfold onceClient; infer_instance

end defs

end EtcdGrove
end Perennial
