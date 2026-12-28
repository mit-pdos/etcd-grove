/-
**The watch stream at grpc's request model** (`InvWatchStream.lean` until 2026-12-28): the client's end of the
stream and the laws of `upAtW`, at `pbWatchRequestU` (`WatchReqCodec.lean`, which imports `InvWatchStream`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchRespCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `upAtW` is grpc's `upAt` at `pbWatchRequestU` (as its docstring says): the bridge through which
the watch proofs use grpc's laws of `upAt` (`srvRecvTok_upAt`, `upLb_at`) without unfolding it. -/
theorem upAtW_eq_upAt (γ : StreamNames) (i : Nat) (m : WatchReqM) :
    upAtW (GF := GF) γ i m = upAt (Req := pbWatchRequestU) γ i m := rfl

theorem upAtW_of_upAt (γ : StreamNames) (i : Nat) (m : WatchReqM) :
    upAt (GF := GF) (Req := pbWatchRequestU) γ i m ⊢ upAtW γ i m := by
  rw [upAtW_eq_upAt]

/-- One position of the up queue holds one watch request (grpc's `upAt_agree`). -/
theorem upAtW_agree (γ : StreamNames) (i : Nat) (m m' : WatchReqM) :
    ⊢ upAtW (GF := GF) γ i m -∗ upAtW γ i m' -∗ ⌜m = m'⌝ := by
  rw [upAtW_eq_upAt, upAtW_eq_upAt]
  iintro H1 H2
  iapply (upAt_agree (Req := pbWatchRequestU) γ i m m')
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- The client's sender token knows every watch request sent (grpc's `cliSendTok_upAt`). -/
theorem cliSendTok_upAtW (γ : StreamNames) (L : List WatchReqM) (i : Nat) (m : WatchReqM) :
    cliSendTok (GF := GF) (Req := pbWatchRequestU) γ L ∗ upAtW γ i m ⊢
      cliSendTok (Req := pbWatchRequestU) γ L ∗ ⌜L[i]? = some m⌝ := by
  rw [upAtW_eq_upAt]
  exact cliSendTok_upAt (Req := pbWatchRequestU) γ L i m

/-- **The client end of a watch stream** (persistent; what `watchClient.Watch` returns, the
`Watch_WatchClient` the client's `watch.go` uses): `cliBidiStreamIs` at the watch messages.
`Send(req)` of a request `watchReqSend req m` with the client's content `Up i m`;
`Recv()` returns a fresh response `watchRespMsg resp m` with the server's content `Dn a md j m` at
the stream's dispatch (`streamDispIs γ a md`, with `Md a md`; phase 7's switch, SW1, R2). -/
abbrev cliWatchStreamIs (cs : GoInterface) (γ : StreamNames) (Up : Nat → WatchReqM → IProp GF)
    (Md : GoString → GrpcMd → IProp GF) (Dn : GoString → GrpcMd → Nat → WatchRespM → IProp GF)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  cliBidiStreamIs cs γ pbWatchRequestU pbWatchResponseU Up Md Dn cd clientRes

end defs

end v3rpc
end EtcdGrove
end Perennial
