/-
**The `Auth_<M>_dist.specO` forms' vocabulary** (#101 item 6, option 2, 2026-12-21): what an admin call's success tells
a caller that gave its lower bound `L₀` of the requested log, as a KV write's (`writeAuD`/`writeCheckedD`): the reply's
committed prefix `L` extends `L₀`. Definitions only. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.go_etcd_io.etcd.client.v3.InvRefund

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **What an admin call's success tells a caller with the lower bound `L₀`** (`adminRepliedD`'s, with
`writeCheckedD`'s `L₀ <+: L`, #101 item 6, 2026-12-21): member `mid` of the endpoints served it; the stamped request,
admitted and applied after the requested prefix `L`, which extends the caller's `L₀`; its result (`adminQh`: the
history update's `Q` if recorded); its header's user one `P` may be bound to. -/
def adminRepliedDL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (P : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ (mid : w64) (hm : apply.HeaderModel) (rq' : apply.IRRModel) (L : List EntryModel),
    servedBy eps Γ mid ∗
    ⌜L₀ <+: L ∧ irrWireOf (apply.withHeader rq hm) rq' ∧ adminDoneM (AuthC.on (Γ.au mid)).isOn Γ.kv rq' L ∧
      userOk P hm.username⌝ ∗
    srvReqLogLb γR L ∗ adminQh Γ.kv rq Q hm L)

open Iris.ProofMode in
/-- `adminRepliedDL` is `adminRepliedD` with the caller's lower bound: forgetting it gives `adminRepliedD`. -/
theorem adminRepliedD_of_DL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (P : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    adminRepliedDL (GF := GF) eps Γ γR P rq Q L₀ ⊢ adminRepliedD eps Γ γR P rq Q := by
  unfold adminRepliedDL adminRepliedD
  iintro ⟨%mid, %hm, %rq', %L, Hs, %Hp, HL, Hq⟩
  iexists mid, hm, rq', L
  iframe Hs HL Hq
  ipureintro; exact Hp.2

end defs

end authd
end etcd_dist
end EtcdGrove
end Perennial
