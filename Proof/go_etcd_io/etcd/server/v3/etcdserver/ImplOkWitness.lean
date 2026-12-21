/-
**Witnesses of etcdserver's `implOk` axioms** (etcd-grove#94 N3, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `monitorClusterVersions`, `monitorStorageVersion`: the model returns at once; the posts give back what
  the preconditions lent (`levelTok 1`; the session receipt `ownToks r 1`), which the real monitors also
  do when they return at `s.stopping` (`server.go:2280`, `2302`).
- `rangeStream`: the model returns `nil` having sent nothing; the post gives back the readers, the trace,
  and the request's mutable fields (`rangeRequestBack_of_own`).
- `leaseTimeToLive` (etcd-grove#94 S, 2026-12-16): the model returns `nil, errors.ErrTimeout`, what the
  real follower path returns once its request timeout expires (`v3_server.go:663-664`); the post's error
  arm: `ErrTimeout` an `errors.New` error (`applyErrIs`), whose `errors.Is` against `lease.ErrLeaseNotFound`
  is false (two leaves of different messages, `errIsTrue_leaf_ne`), so the not-found clause holds vacuously
  (`notes/axiom-review/pinS-lease.md`). The same model is `implOk_peerProto`'s witness (narrow R1, 2026-12-21).
`NewRaftLoggerZap` is proved over its body since pinS boot, 2026-12-16 (`notes/axiom-review/pinS-boot.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImplOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheckLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `monitorClusterVersions`'s model: it returns. -/
theorem EtcdServer.monitorClusterVersions.implOk_witness :
    EtcdServer.monitorClusterVersions.implSpec (GF := GF) (hG := hG) (λ: "s", λ: "_", #() : val) := by
  intro on s E ρ
  wp_start as ⟨_, _, _, Htk⟩
  iapply HΦ
  iexact Htk

/-- `monitorStorageVersion`'s model: it returns. -/
theorem EtcdServer.monitorStorageVersion.implOk_witness :
    EtcdServer.monitorStorageVersion.implSpec (GF := GF) (hG := hG) (λ: "s", λ: "_", #() : val) := by
  intro on s E ρ γp r
  wp_start as ⟨_, _, _, _, _, Hr, _, Htk⟩
  iapply HΦ
  iframe Hr Htk

/-- `rangeStream`'s model: it returns `nil`, having sent nothing. -/
theorem EtcdServer.rangeStream.implOk_witness :
    EtcdServer.rangeStream.implSpec (GF := GF) (hG := hG)
      (λ: "s", λ: "ctx", λ: "r", λ: "rs", #GoInterface.nil : val) := by
  intro s E ρ γr ctx cd t te r o rs Ψ Ξ
  wp_start as ⟨_, _, Hrd, Hlg, _, _, Htr, Hr, _, _, _⟩
  iapply HΦ
  iframe Hrd Hlg
  isplitl [Htr]
  · iexists te; iexact Htr
  isplitl [Hr]
  · iapply rangeRequestBack_of_own $$ Hr
  ileft
  ipureintro
  rfl

/-- `leaseTimeToLive`'s model: `return nil, errors.ErrTimeout` (the follower path's request timeout,
`v3_server.go:663-664`). -/
def EtcdServer.leaseTimeToLive.implModel : val :=
  LamV "s" (Lam "ctx" (Lam "r"
    (Pair (Val #(null : Loc))
      (App (Val (GoInstruction (GoLoad go.error)))
        (App (Val (GoInstruction (GlobalVarAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout)))
          (Val #()))))))

/-- `leaseTimeToLive`'s model meets the axiom's statement: the error arm, `ErrTimeout`. -/
theorem EtcdServer.leaseTimeToLive.implOk_witness :
    EtcdServer.leaseTimeToLive.implSpec (GF := GF) (hG := hG) EtcdServer.leaseTimeToLive.implModel := by
  intro _ s E ρ γr γl ctx cd r dq v m
  wp_start as ⟨-, -, -, -, -, -, -, -, Htk, -, -, Hr⟩
  -- `ErrTimeout`: an `errors.New` error with its message cell (the errors package's facts)
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Herr
  icases Hei with ⟨-, #Hev, #HEC⟩
  ihave #NTO := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout)
    (m := go!"etcdserver: request timed out")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ Hev
  ihave #CTO := EtcdGrove.errVarCells_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout)
    (m := go!"etcdserver: request timed out")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ HEC
  ihave #LTO := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NTO
  iunfold errVarLeaf at LTO
  icases LTO with ⟨%eTO, #HeTO, %HlTO, #HmTO⟩
  -- `ErrLeaseNotFound`'s message cell (the lease package's facts)
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hlp
  icases Hli with ⟨-, -, -, -, -, -, -, #CLNF, -⟩
  ihave #Hap := EtcdGrove.errVarApart_of go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
    go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound go!"etcdserver: request timed out"
    go!"lease not found" (by decide) $$ CTO CLNF
  iunfold errVarApart at Hap
  icases Hap with ⟨%e1, %e2, #H1, #H2, %Hne⟩
  icombine HeTO H1 gives %h1
  cases h1
  try unfold EtcdServer.leaseTimeToLive.implModel
  wp_auto
  iapply HΦ
  iframe Htk Hr
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by simp⟩
  isplitr
  · iapply applyErrIs_leaf eTO HlTO $$ HmTO
  imodintro
  iintro %e #He Hi -
  icombine H2 He gives %h2
  cases h2
  iexfalso
  iapply errIsTrue_leaf_ne eTO _ HlTO Hne $$ Hi

/-- `leaseTimeToLive`'s model meets `implOk_peerProto`'s statement (narrow R1, 2026-12-21: `implOk`'s without
`leasePeersOk`), by the same proof: the error arm, `ErrTimeout`. -/
theorem EtcdServer.leaseTimeToLive.implOk_peerProto_witness :
    EtcdServer.leaseTimeToLive.implSpecPeer (GF := GF) (hG := hG) EtcdServer.leaseTimeToLive.implModel := by
  intro s E ρ γr γl ctx cd r dq v m
  wp_start as ⟨-, -, -, -, -, -, -, -, Htk, -, -, Hr⟩
  -- `ErrTimeout`: an `errors.New` error with its message cell (the errors package's facts)
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Herr
  icases Hei with ⟨-, #Hev, #HEC⟩
  ihave #NTO := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout)
    (m := go!"etcdserver: request timed out")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ Hev
  ihave #CTO := EtcdGrove.errVarCells_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout)
    (m := go!"etcdserver: request timed out")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ HEC
  ihave #LTO := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NTO
  iunfold errVarLeaf at LTO
  icases LTO with ⟨%eTO, #HeTO, %HlTO, #HmTO⟩
  -- `ErrLeaseNotFound`'s message cell (the lease package's facts)
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hlp
  icases Hli with ⟨-, -, -, -, -, -, -, #CLNF, -⟩
  ihave #Hap := EtcdGrove.errVarApart_of go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
    go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound go!"etcdserver: request timed out"
    go!"lease not found" (by decide) $$ CTO CLNF
  iunfold errVarApart at Hap
  icases Hap with ⟨%e1, %e2, #H1, #H2, %Hne⟩
  icombine HeTO H1 gives %h1
  cases h1
  try unfold EtcdServer.leaseTimeToLive.implModel
  wp_auto
  iapply HΦ
  iframe Htk Hr
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by simp⟩
  isplitr
  · iapply applyErrIs_leaf eTO HlTO $$ HmTO
  imodintro
  iintro %e #He Hi -
  icombine H2 He gives %h2
  cases h2
  iexfalso
  iapply errIsTrue_leaf_ne eTO _ HlTO Hne $$ Hi

end witnesses

end EtcdGrove
end Perennial
