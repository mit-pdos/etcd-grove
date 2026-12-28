/-
**The peer mux's per-request resource, lent to each route** (#85, h37, 2026-12-05;
`notes/newpeerhandler-assembly.md` §2, §5 item 4): `NewPeerHandler_dist`'s handler lends each request
`Rs_peer = peerReqRes γn τ ∗ threadTok` (`Serve`'s goroutine token, S1/S2); each route needs its own `X_r`
(`http.rsLends Rs_peer X_r`, then `http.handlerFor_lend`). No trusted text: definitions and proved lemmas.
Lean-first (no Rocq counterpart).

* raft (`srvServeRes γn τ`): the token framed (`etcdhttp.peerLend_raft`);
* lease (`levelTok 0`): the token's level 0 (`etcdhttp.peerLend_lease`);
* the routes that read the server (hashKV, leases, downgrade, version): parts of one loan (`etcdhttp.peerLoan`), levels 0
  and 5 of the token and what its levels 3 and 4 borrow from the member's pools (`etcdhttp.peerLend_pools`,
  `srvReqPools_borrow`), at either kind of member: one that never stops, or one that may, whose routes then attach to it to
  read the store (#102 item 6, 2026-12-27). **Only under a later**: the pools' items are not timeless (the reader slots are
  `sync.ownRWMutex`, which holds the lock's invariant), `borrowL` gives `▷ R`, and nothing in a request's `handlerFor`
  contract (no later credit, unlike grpc's run contract, which has `£ 1`) strips it before the route's handler runs. So
  the route specs are stated at the need `▷ X` (h39, 2026-12-05, coordinator-E #85 7432141209), true of Go since a
  handler takes a step, the call, before it reads `X`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerServeOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Perennial.Proof.ThreadPool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqPoolLend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section levels
variable {GF : BundledGFunctors} [AllG GF] [hT : ThreadGS GF]

/-- Levels 0 to 5 of a thread token, and the rest (`6 ≤ T`). -/
theorem etcdhttp.threadTok_levels05 (HT : 6 ≤ hT.threadBound) :
    threadTok (GF := GF) ⊣⊢
      levelTok 0 ∗ levelTok 1 ∗ levelTok 2 ∗ (levelTok 3 ∗ levelTok 4) ∗ levelTok 5 ∗ threadTokFrom 6 := by
  refine (threadTokFrom_succ 0 (by omega)).trans ?_
  refine sep_congr .rfl ((threadTokFrom_succ 1 (by omega)).trans ?_)
  refine sep_congr .rfl ((threadTokFrom_succ 2 (by omega)).trans ?_)
  refine sep_congr .rfl ((threadTokFrom_succ 3 (by omega)).trans ?_)
  refine (sep_congr .rfl ((threadTokFrom_succ 4 (by omega)).trans
    (sep_congr .rfl (threadTokFrom_succ 5 (by omega))))).trans ?_
  exact sep_assoc.symm

end levels

section lends
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The raft routes' need**: the transport's reader token, the goroutine's token framed. -/
theorem etcdhttp.peerLend_raft (γn : NetNames GF) (τ : SrvTr GF) :
    ⊢ http.rsLends iprop(peerReqRes γn τ ∗ threadTok) (srvServeRes γn τ) := by
  unfold peerReqRes
  exact http.rsLends_frame _ _

/-- **A route whose need is the peer's request view** (`peerReqRes γn τ`: the promote route's interim axiom). -/
theorem etcdhttp.peerLend_req (γn : NetNames GF) (τ : SrvTr GF) :
    ⊢ http.rsLends iprop(peerReqRes γn τ ∗ threadTok) (peerReqRes γn τ) :=
  http.rsLends_frame _ _

/-- **The lease routes' need**: level 0 of the goroutine's token. -/
theorem etcdhttp.peerLend_lease (Rs : IProp GF) :
    ⊢ http.rsLends iprop(Rs ∗ threadTok) (levelTok 0) := by
  unfold http.rsLends
  iintro !> ⟨HR, Ht⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Ht with ⟨H0, H1⟩
  imodintro
  iframe H0
  iintro H0
  imodintro
  iframe HR
  iapply (threadTok_level0 (GF := GF)).2
  iframe

/-- **What the routes that read the server need, under a later** (#102 item 6, 2026-12-27): of the goroutine's token,
levels 0 and 5; and, borrowed with its levels 3 and 4 from the member's pools (`srvReqPools_borrow`), the rest of what
`attach` takes and reader slots of `bemu` and of the read loop's lock. -/
def etcdhttp.peerLoan (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames) (nv : Bool) : IProp GF :=
  iprop(levelTok 0 ∗ srvAttachRes s γg E.γ E.γlv nv ∗ srvBemuReaderAt s E.γbe E.γlv ∗ srvReadReader s γr)

theorem etcdhttp.peerLend_pools (HT : 6 ≤ threadBound GF) (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (nv : Bool) :
    srvReqPools s E γr nv ⊢ ∃ γg : GoNames,
      http.rsLends iprop(Rs ∗ threadTok) iprop(▷ etcdhttp.peerLoan s E γr γg nv) := by
  iintro #Hp
  ihave ⟨%γg, #HB⟩ := srvReqPools_borrow s E γr nv $$ Hp
  iexists γg
  unfold http.rsLends
  iintro !> ⟨HR, Ht⟩
  icases (etcdhttp.threadTok_levels05 (GF := GF) HT).1 $$ Ht with ⟨H0, H1, H2, H34, H5, H6⟩
  imod HB $$ H34 with ⟨HL, Hback⟩
  imodintro
  isplitl [H0 H5 HL]
  · inext
    iunfold srvReqLoan at HL
    icases HL with ⟨⟨Hwg, Hsr⟩, Hbe, Hrd⟩
    iunfold etcdhttp.peerLoan
    iunfold srvAttachRes
    iframe H0 H5 Hwg Hsr Hbe Hrd
  iintro HL
  iunfold etcdhttp.peerLoan at HL
  iunfold srvAttachRes at HL
  icases HL with ⟨>H0, ⟨Hwg, Hsr, >H5⟩, Hbe, Hrd⟩
  imod Hback $$ [Hwg Hsr Hbe Hrd] with H34
  · inext; iunfold srvReqLoan; iframe Hwg Hsr Hbe Hrd
  imodintro
  iframe HR
  iapply (etcdhttp.threadTok_levels05 (GF := GF) HT).2
  iframe H0 H1 H2 H34 H5 H6

/-- A part of what is lent under a later. -/
theorem etcdhttp.rsLends_part (Rs X Y : IProp GF) (h : X ⊢ Y ∗ (Y -∗ X)) :
    http.rsLends Rs iprop(▷ X) ⊢ http.rsLends Rs iprop(▷ Y) := by
  unfold http.rsLends
  iintro #HL !> HR
  imod HL $$ HR with ⟨HX, Hback⟩
  ihave HX : iprop(▷ (Y ∗ (Y -∗ X))) $$ [HX]
  · inext; iapply h $$ HX
  icases HX with ⟨HY, Hc⟩
  imodintro
  iframe HY
  iintro HY
  iapply Hback
  inext
  iapply Hc $$ HY

/-- **The hashKV route's need**: level 0, and what it attaches with. -/
theorem etcdhttp.peerLend_hkv (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames)
    (nv : Bool) :
    http.rsLends Rs iprop(▷ etcdhttp.peerLoan s E γr γg nv) ⊢
      http.rsLends Rs iprop(▷ (levelTok 0 ∗ srvAttachRes s γg E.γ E.γlv nv)) := by
  apply etcdhttp.rsLends_part
  unfold etcdhttp.peerLoan
  iintro ⟨H0, HA, Hr⟩
  iframe H0 HA
  iintro ⟨H0, HA⟩
  iframe H0 HA Hr

/-- **The downgrade route's need**: a reader slot of the read loop's lock. -/
theorem etcdhttp.peerLend_dgL (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames)
    (nv : Bool) :
    http.rsLends Rs iprop(▷ etcdhttp.peerLoan s E γr γg nv) ⊢ http.rsLends Rs iprop(▷ srvReadReader s γr) := by
  apply etcdhttp.rsLends_part
  unfold etcdhttp.peerLoan
  iintro ⟨H0, HA, Hb, Hr⟩
  iframe Hr
  iintro Hr
  iframe H0 HA Hb Hr

/-- **The lease routes' need** (lease timing S5 stage B, `LeaseHandler`'s per-request resource): level 0 and a reader
slot of the read loop's lock. -/
theorem etcdhttp.peerLend_leaseL (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames)
    (nv : Bool) :
    http.rsLends Rs iprop(▷ etcdhttp.peerLoan s E γr γg nv) ⊢
      http.rsLends Rs iprop(▷ (levelTok 0 ∗ srvReadReader s γr)) := by
  apply etcdhttp.rsLends_part
  unfold etcdhttp.peerLoan
  iintro ⟨H0, HA, Hb, Hr⟩
  iframe H0 Hr
  iintro ⟨H0, Hr⟩
  iframe H0 HA Hb Hr

/-- **The version route's need** (`/version` Stage C): a named reader slot of `bemu`, what `StorageVersion` attaches with,
and level 0. -/
theorem etcdhttp.peerLend_verLive (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames)
    (nv : Bool) :
    http.rsLends Rs iprop(▷ etcdhttp.peerLoan s E γr γg nv) ⊢
      http.rsLends Rs iprop(▷ (srvBemuReaderAt s E.γbe E.γlv ∗ srvAttachRes s γg E.γ E.γlv nv ∗ levelTok 0)) := by
  apply etcdhttp.rsLends_part
  unfold etcdhttp.peerLoan
  iintro ⟨H0, HA, Hb, Hr⟩
  iframe H0 HA Hb
  iintro ⟨Hb, HA, H0⟩
  iframe H0 HA Hb Hr

end lends

end EtcdGrove
end Perennial
