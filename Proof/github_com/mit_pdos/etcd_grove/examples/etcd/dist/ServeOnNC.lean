/- Lean-first (no Rocq counterpart).

**The auth-on `Serve` of a member that never crashes: its own lemmas** (#98 srvd-on2, 2026-12-19). In the no-crash line
the member's live auth names are the view's (`memberUpOnL … (Γ.au mid)`), so the crash line's bridge from a stable
history to the live one (`readBridge`, `floorLive`) is the identity and is not needed: the entries convert at the view
directly (the `_M` lemmas of `AuthOn*.lean`). What the linking module `ServeOnNCLinked.lean` needs beyond them:

- `kvInvOn_rlog`: the KV invariant's requested log is raft's (as `kvInvOn_c0`, the start index);
- `watchRun_NC`: the Watch stream's run at the view, from the member's (`watchRun_live` without the bridge:
  `watchUpOn_M`, `watchDnOn_M`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthWatchBridge

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The KV invariant's requested log is raft's (`kvInv`'s `γk.rlog = γ.raft.log`). -/
theorem kvInvOn_rlog (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk ={E}=∗ ⌜γk.rlog = γ.raft.log⌝ := by
  iintro #Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.2.2.2.1

/-- **The Watch stream at the view, from the member's run** (no crash): `watchRun_live` at a member whose auth names
are the view's, the requests by `watchUpOn_M` and the responses by `watchDnOn_M`. -/
theorem watchRun_NC (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF)
    (hM : R.E.authMode = .on (Γ.au mid)) (mh : val) (srv : GoInterface) (sics : List GoFunc) :
    memberWV (srvTLSId R.s) Γ mid ∗ watchSrvAtVOn Γ mid R W ∗
      grpcStreamRunOk (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) mh srv sics
        (v3rpc.watchUp R) (fun md => v3rpc.watchSpec R W (auth.mdTokenOf md)) ⊢
      grpcStreamRunOk (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) mh srv sics
        (watchUpVOn Γ mid) (watchSendSpec Γ mid) := by
  unfold grpcStreamRunOk
  iintro ⟨#Hmw, #Hw, #Hrun⟩ !> %γ %Dn %ci %cd %st %info Hspec HT Hlc Hst Hraw
    Hrecv Hsend Haux Hinfo
  iunfold grpcStreamSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, #Hdn⟩
  iunfold watchSendSpec at Hdn
  let D := v3rpc.watchDn γ R W (auth.mdTokenOf md)
  ihave #Hdn' := watchDnOn_M Γ mid R.s R W rfl $$ [Hmw Hw]
  · iframe Hmw Hw
  ihave #Hraw' := rawWatchStream_live (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU)
      st γ ci cd (watchUpVOn Γ mid) (v3rpc.watchUp R) Dn D $$ [Hraw]
  · iframe Hraw
    isplitr
    · iintro !> %i %m Hu Hnc
      imodintro; iframe Hnc
      iapply (watchUpOn_M Γ mid R hM i m)
      iexact Hu
    iintro !> %j %m Hd
    imod Hdn' $$ %md %γ %j %m Hd with Hd'
    imodintro; iapply Hdn $$ %j %m Hd'
  iapply Hrun $$ %γ %D %ci %cd %st %info [] HT Hlc Hst Hraw' Hrecv Hsend Haux Hinfo
  iunfold grpcStreamSpecAt
  iexists md; iframe Hmd
  simp only [v3rpc.watchSpec, v3rpc.watchStreamSpec]
  iintro !> %j %m; isplit <;> iintro H <;> iexact H

end Perennial.EtcdGrove.etcd_dist.authon
