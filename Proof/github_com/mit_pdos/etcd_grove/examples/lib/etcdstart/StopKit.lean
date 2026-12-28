/-
**What a member needs to stop its server** (#102 item 6, 2026-12-24). Lean-first.

`stopKit s ρ`: all that `s.Stop()` (`EtcdServer.Stop`) takes of a started member, but for the evidence that the server
applied the cluster's bootstrap log (`srvBootApplied ρ`, which its readiness gives). `stopKit_stop` is the call.

`stopUp s ρ` (2026-12-27): a started member whose program will stop it and never serve gRPC (`Config.StopAfter`, at a
first start): `stopKit`, and what its peers' and its health routes use of it, whose requests attach (`srvStopPools`). Which
of the two a start makes is chosen when it calls `Start` (`EtcdServer.Start.spec`'s `nv`): a member that serves gRPC has
given up its stop right. (Until then a start could still choose, `stopOr`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerServeOk
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Stop

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A thread token gives its level 2, which `EtcdServer.Stop.spec_built` borrows the transport's reader slot with. -/
theorem threadTok_level2 (HT : 3 ≤ threadBound GF) : threadTok (GF := GF) ⊢ levelTok 2 := by
  iintro H
  icases (threadTok_level0 (GF := GF)).1 $$ H with ⟨-, H⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by omega)).1 $$ H with ⟨-, H⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by omega)).1 $$ H with ⟨H, -⟩
  iexact H

/-- See the file header. -/
def stopKit (s : Loc) (ρ : ReqNames) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (γw : GName) (γg : GoNames) (dd : GoString) (Img : IProp GF),
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvRevokeBuilt s E ∗
    srvGoRes s ∗ srvLgReader s ∗ srvDataDir s dd ∗ srvStopRightG s γg E ρ dd Img (srvStopReq s E ρ dd))

/-- **`s.Stop()` of a ready member.** The later credit is for the borrow of the transport's reader slot (`spec_built`).
What the stop left (its escrow) is dropped: the member's program returns after it. -/
theorem stopKit_stop (wp_Stop : EtcdServer.Stop.spec (GF := GF) (hG := hG)) (HLv : srvLevels (GF := GF))
    (s : Loc) (ρ : ReqNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        stopKit s ρ ∗ srvBootApplied ρ ∗ £ 1 }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Stop")) (Val #()))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, H, #Hboot, Hlc⟩ HΦ
  iunfold stopKit at H
  icases H with ⟨%E, %γw, %γg, %dd, %Img, #Hreq, #Hrd, #Hrs, Hgo, Hlg, #Hdd, Hright⟩
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨-, Htok⟩
  ihave H2 := threadTok_level2 (by unfold srvLevels srvLevelK srvRevokeK at HLv; omega) $$ Htok
  iapply (EtcdServer.Stop.spec_built wp_Stop s γg E ρ { ρ with wait := γw } ρ.rd dd Img (srvStopReq s E ρ dd))
    $$ [Hlg Hlc H2 Hright]
  · iframe Hpkg Hreq Hrd Hlg Hrs Hlc H2 Hright
    iapply srvStopReq_intro
    iframe Hboot Hdd
  iintro !> -
  iapply HΦ
  itrivial

/-- What the peer and the health routes of a member that may stop use of it (persistent). -/
def stopFacts (s : Loc) (ρ : ReqNames) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (γw : GName),
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗
    srvPeerServeOk s E { ρ with wait := γw } ∗ srvAuthLb s E ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd false ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗ □ (⌜ρ.kv.au = true⌝ → srvRootAuthAt s E.authMode))

instance stopFacts_persistent (s : Loc) (ρ : ReqNames) : Persistent (stopFacts (GF := GF) s ρ) := by
  unfold stopFacts; infer_instance

/-- See the file header. -/
def stopUp (s : Loc) (ρ : ReqNames) : IProp GF := iprop(stopKit s ρ ∗ stopFacts s ρ)

/-- A member started to be stopped, from what `Start` gives at `nv = false`. -/
theorem stopUp_intro (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF) (γw : GName) (γg : GoNames) (dd dd' : GoString)
    (Img : IProp GF) :
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd false ∗ clusterVersionOk s ∗
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗ □ (⌜ρ.kv.au = true⌝ → srvRootAuthAt s E.authMode) ∗
      srvGoRes s ∗ srvLgReader s ∗ srvDataDir s dd' ∗ srvStopRightG s γg E ρ dd Img (srvStopReq s E ρ dd) ⊢
    stopUp (GF := GF) s ρ := by
  iintro ⟨#Hreq, #Hrd, #Hlb, #Hrvb, #Hpool, #Hcvo, #Hl1, #Hl2, #Hcca, #Hroot, Hgo, Hlg, #Hdir, Hright⟩
  icases srvStopRightG_dd s γg E ρ dd dd' _ _ $$ [Hright] with ⟨%hdd, Hright⟩
  · iframe Hright Hdir
  subst hdd
  iunfold stopUp
  isplitl [Hgo Hlg Hright]
  · iunfold stopKit
    iexists E, γw, γg, dd, Img
    iframe Hreq Hrd Hrvb Hgo Hlg Hdir Hright
  iunfold stopFacts
  iexists E, γw
  iframe Hreq Hrd Hlb Hrvb Hpool Hcca Hroot
  iapply srvPeerServeOk_intro ρ.kv.au s E { ρ with wait := γw }
  iframe Hreq Hrd Hl1 Hl2 Hcvo
  iexact Hpool

/-- What `NewPeerHandler` takes of it: its request view, its peer routes' footprint, and the logger's reader slot, lent. -/
theorem stopUp_req (s : Loc) (ρ : ReqNames) :
    stopUp (GF := GF) s ρ ⊢ (srvLgReader s -∗ stopUp s ρ) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold stopUp at H
  icases H with ⟨H, #Hf⟩
  iunfold stopKit at H
  icases H with ⟨%E, %γw, %γg, %dd, %Img, #Hreq, #Hrd, #Hrs, Hgo, Hlg, #Hdd, Hright⟩
  isplitl [Hgo Hright]
  · iintro Hlg
    iunfold stopUp
    iframe Hf
    iunfold stopKit
    iexists E, γw, γg, dd, Img
    iframe Hreq Hrd Hrs Hgo Hlg Hdd Hright
  iframe Hlg
  iunfold stopFacts at Hf
  icases Hf with ⟨%E', %γw', #Hreq', -, #Hps, -⟩
  iexists ρ.kv.au, E', { ρ with wait := γw' }
  iframe Hreq' Hps
  ipureintro; rfl

end

end etcdstart
end EtcdGrove
end Perennial

end
