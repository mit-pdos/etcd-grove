/- Call the real MoveLeader method behind its admin guard (#101 item 10).
The server's `MoveLeader` is the inner method's callee under the caller's
logger reader slot, from `EtcdServer.MoveLeader.spec`. All loans return even
if auth refuses, this member is not the leader, or the transfer fails. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__MoveLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authMaintenanceServer__MoveLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MoveLeader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The server's `MoveLeader` as `maintenanceServer.MoveLeader`'s callee** (the glue): from the
server's request and read views and a context the request path passes, at the caller's logger
reader slot (`srvLgReader s`, which `EtcdServer.MoveLeader.spec` lends to `s.Logger()` and gives
back), whatever else (`F`) the handler keeps meanwhile. Its sentinels are forgotten. -/
theorem moveLeaderCallee_of_server (hML : EtcdServer.MoveLeader.spec (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (F : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ mvcc.txnCtx ctx cd ⊢
      □ v3rpc.moveLeaderCallee s ctx iprop(F ∗ srvLgReader s) := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hctx⟩
  unfold v3rpc.moveLeaderCallee
  iintro !> %lead %tr %Φ !> ⟨HF, Hl⟩ HΦ
  iapply (hML s E ρ γr ctx cd lead tr) $$ [Hl] [HΦ HF]
  · iframe Hl; iframe #
  inext
  iintro %err ⟨Hl, Hout⟩
  iapply HΦ
  iframe HF Hl
  icases Hout with (%h | ⟨%h, #Ha, -⟩)
  · ileft; ipureintro; exact h
  · iright; iframe Ha; ipureintro; exact h

/-- `rpctypes.ErrGRPCNotLeader` holds a `*status.Error` (`rpctypes`' package fact, its map values
`rpctypesMapVals`), which `maintenanceServer.MoveLeader` returns on a member that is not the
leader. -/
theorem errVarSet_notLeader :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet
        go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNotLeader := by
  iintro #Hpv
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpr
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #R, -⟩
  icases R with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e, #He, #Hs, -⟩, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet
  iexists e
  iframe #

abbrev mlPin (s : Loc) (A : v3rpc.KVAns GF) : IProp GF :=
  iprop(A.revR ∗ srvLgReader s)

abbrev mlResult (s : Loc) (A : v3rpc.KVAns GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(A.revR ∗ srvLgReader s ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ c : MoveLeaderRespC, moveLeaderRespRoC resp c) ∨
     (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

abbrev mlSlot (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(mlPin s A ∗ E.RD)

abbrev moveLeaderWireSpec : GrpcSpecMd (pbMoveLeaderRequest (GF := GF)) pbMoveLeaderResponse :=
  maintSpecMd etcdMoveLeaderSpecV

abbrev moveLeaderHandler (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"MoveLeader")
    (mlSlot s A E) moveLeaderWireSpec

theorem mlGuarded (hin : v3rpc.maintenanceServer.MoveLeader.spec (GF := GF))
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ms s : Loc) (cid mid sid : w64)
    (ci : GoInterfaceOk) (r : Loc) (c : MoveLeaderReqC) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      structFieldRef v3rpc.maintenanceServer go!"rg" ms ↦□
        (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
      structFieldRef v3rpc.maintenanceServer go!"lt" ms ↦□
        (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
      structFieldRef EtcdServer go!"memberID" s ↦□ sid ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      moveLeaderReqRoC r c ∗ □ v3rpc.moveLeaderCallee s ci (mlPin s A) ⊢
    v3rpc.guardedOk2 (adminRes E.authMode) (mlPin s A) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"MoveLeader" ms (GoInterface.ok ci) r
      (mlResult s A) := by
  iintro ⟨#Hp, #Hrg, #Hlt, #Hsid, #Hhdr, #Hq, #Hcall⟩
  ihave #HNL := errVarSet_notLeader $$ Hp
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hr, Hl⟩, HD, -⟩ HR
  iapply (hin ms s A cid mid sid ci r c (srvLgReader s)) $$
    [$Hp $Hrg $Hlt $Hsid $Hhdr $HNL $Hq $Hr $Hl $Hcall]
  inext
  iintro %resp %err ⟨Hr, Hl, Hout⟩
  iapply HR
  iframe HD
  unfold mlResult
  iframe

theorem moveLeaderHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.MoveLeader.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.MoveLeader.spec (GF := GF))
    (hML : EtcdServer.MoveLeader.spec (GF := GF))
    (s p : Loc) (C : v3rpc.GrpcCfg GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      maintenanceAt s C p ⊢ moveLeaderHandler s C.A C.E p := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hm⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  ihave ⟨%sid, #Hsid⟩ := isServerReqM_memberID _ s C.E ρ $$ Hreq
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, -, -, #Hhdr, #Hfields, -⟩
  ihave #Haa : v3rpc.authAdminIs aa s C.E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact haa
  iunfold v3rpc.maintFields at Hfields
  icases Hfields with ⟨%lg, -, -, -, -, -, #Hrg, #Hlt, -⟩
  unfold moveLeaderHandler grpcHandlerOkMd
  iintro %q %Φ %Ψ %ci %cd %r !> %R ⟨⟨Hpin, HD⟩, #Hctx, #Hrc, #Hq, Hpre⟩ HR
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold moveLeaderWireSpec, maintSpecMd, etcdMoveLeaderSpecV at Hspec
  icases Hspec with ⟨⟨-, Hpost⟩, #Hdeny⟩
  isimp only [pbMoveLeaderRequest] at Hq
  ihave #Htxn : mvcc.txnCtx ci cd $$ []
  · iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hcall := moveLeaderCallee_of_server hML s C.E ρ ρ.rd ci cd C.A.revR $$ [$Psrv $Hreq $Hread $Htxn]
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  ihave #Hguard := mlGuarded hin C.A C.E ms s cid mid sid ci r q $$
    [$Hp $Hrg $Hlt $Hsid $Hhdr $Hq $Hcall]
  iapply (hauth p ms aa s C.E ci cd (auth.mdTokenOf md) true r
    (mlPin s C.A) (mlResult s C.A) 0) $$
    [$Hp $Hams $Haa $Hlb $Hlib $HD $Hguard $Hpin]
  · isplitr
    · iexact Htxn
    isplitr
    · iintro !> -; iexact Htok
    iintro !> %h; cases h
  inext
  iintro %resp %err ⟨HD, Hout⟩
  iunfold v3rpc.guardOutC at Hout
  icases Hout with (Hout | ⟨%he, Hpin, %e0, -, ⟨-, #Hsafe⟩, -⟩)
  · iunfold mlResult at Hout
    icases Hout with ⟨HRd, Hl, Hout⟩
    icases Hout with (⟨%he, %c, #Hc⟩ | ⟨%he, #Hsafe⟩)
    · subst err
      ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
      ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbMoveLeaderResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold mlSlot mlPin
      iframe HRd Hl HD Herr HSo
      iintro -; simp only [pbMoveLeaderResponse]
      iexists c
      iframe Hc
      have hel : (∀ a : MoveLeaderRespC, Φ a) ⊢ Φ c := forall_elim c
      iapply hel $$ Hpost
    · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbMoveLeaderResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold mlSlot mlPin
      iframe HRd Hl HD Herr HSo
      iintro %h; exact (he.2 h).elim
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    ihave #HSo := srvOutOk_other (pbMoveLeaderResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold mlSlot
    iframe Hpin HD Herr HSo
    iintro %h; exact (he.2 h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
