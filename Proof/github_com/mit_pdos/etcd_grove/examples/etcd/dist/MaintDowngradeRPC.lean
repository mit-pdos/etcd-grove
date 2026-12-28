/- Call the real Downgrade method behind its admin guard (#102 item 10), in the form of `MaintMoveLeaderRPC.lean`.
The server's `Downgrade` is the inner method's callee under the caller's logger and read-loop reader slots,
from `EtcdServer.Downgrade.spec`. The clients' contract (`etcdDowngradeSpecV`) gives its premise on the
request (`srvDgReqOk`), and its success is the reply's fact (`srvDgOk`). All loans return, on every path. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Downgrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authMaintenanceServer__Downgrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Downgrade
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.VersionDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeMsg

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

/-- **The server's `Downgrade` as `maintenanceServer.Downgrade`'s callee** (the glue): of a request under the
clients' contract, at a context the request path passes, under the caller's reader slots (`srvDgTok`). -/
theorem downgradeCallee_of_server (hD : EtcdServer.Downgrade.spec (GF := GF))
    (s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (r : Loc) (c : DowngradeReqC) (hc : srvDgReqOk c) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvDgView s γr ∗ mvcc.txnCtx ctx cd ∗ downgradeReqRoC r c ⊢
      □ v3rpc.downgradeCallee s ctx r (srvDgOk c) (srvDgTok s γr) := by
  iintro ⟨#Hp, #Hv, #Hctx, #Hr⟩
  unfold v3rpc.downgradeCallee
  iintro !> %Φ !> Hl HΦ
  iapply (hD s γr ctx cd r c) $$ [Hl] HΦ
  iframe Hl; iframe #
  ipureintro; exact hc

abbrev dgPin (s : Loc) (A : v3rpc.KVAns GF) (γr : ReadNames) : IProp GF :=
  iprop(A.revR ∗ srvDgTok s γr)

/-- The inner method's answer: a frozen response without unknown fields, and then `ok`; or an error. -/
abbrev dgResult (s : Loc) (A : v3rpc.KVAns GF) (γr : ReadNames) (ok : Prop) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(A.revR ∗ srvDgTok s γr ∗
    ((⌜err = GoInterface.nil ∧ ok⌝ ∗ ∃ c : DowngradeRespC, downgradeRespRoC resp c ∗ ⌜asciiStr c.version ∧ c.uf = []⌝) ∨
     (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

abbrev dgSlot (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(dgPin s A γr ∗ E.RD)

abbrev downgradeWireSpec : GrpcSpecMd (pbDowngradeRequest (GF := GF)) pbDowngradeResponse :=
  maintSpecMd etcdDowngradeSpecV

abbrev downgradeHandler (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (γr : ReadNames) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Downgrade")
    (dgSlot s A E γr) downgradeWireSpec

theorem dgGuarded (hin : v3rpc.maintenanceServer.Downgrade.spec (GF := GF))
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (γr : ReadNames) (ms s : Loc) (cid mid : w64)
    (ci : GoInterfaceOk) (r : Loc) (ok : Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      structFieldRef v3rpc.maintenanceServer go!"d" ms ↦□
        (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      □ v3rpc.downgradeCallee s ci r ok (srvDgTok s γr) ⊢
    v3rpc.guardedOk2 (adminRes E.authMode) (dgPin s A γr) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"Downgrade" ms (GoInterface.ok ci) r
      (dgResult s A γr ok) := by
  iintro ⟨#Hp, #Hd, #Hhdr, #Hcall⟩
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hr, Hl⟩, HD, -⟩ HR
  iapply (hin ms s A cid mid ci r ok (srvDgTok s γr)) $$ [$Hp $Hd $Hhdr $Hr $Hl $Hcall]
  inext
  iintro %resp %err ⟨Hr, Hl, Hout⟩
  iapply HR
  iframe HD
  unfold dgResult
  iframe

theorem downgradeHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.Downgrade.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.Downgrade.spec (GF := GF))
    (hD : EtcdServer.Downgrade.spec (GF := GF))
    (s p : Loc) (C : v3rpc.GrpcCfg GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      maintenanceAt s C p ∗ etcdhttp.verSrvOk s ⊢ downgradeHandler s C.A C.E ρ.rd p := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hm, #Hver⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  iunfold etcdhttp.verSrvOk at Hver
  ihave #Hview := srvDgView_of _ s C.E ρ ρ.rd $$ [$Hreq $Hread $Hver]
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, -, -, #Hhdr, #Hfields, -⟩
  ihave #Haa : v3rpc.authAdminIs aa s C.E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact haa
  iunfold v3rpc.maintFields at Hfields
  icases Hfields with ⟨%lg, -, -, -, -, -, -, -, #Hdf, -⟩
  unfold downgradeHandler grpcHandlerOkMd
  iintro %q %Φ %Ψ %ci %cd %r !> %R ⟨⟨Hpin, HD⟩, #Hctx, #Hrc, #Hq, Hpre⟩ HR
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold downgradeWireSpec, maintSpecMd, etcdDowngradeSpecV at Hspec
  icases Hspec with ⟨⟨%hq, Hpost⟩, #Hdeny⟩
  isimp only [pbDowngradeRequest] at Hq
  ihave #Htxn : mvcc.txnCtx ci cd $$ []
  · iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hcall := downgradeCallee_of_server hD s ρ.rd ci cd r q hq.2 $$ [$Psrv $Hview $Htxn $Hq]
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  ihave #Hguard := dgGuarded hin C.A C.E ρ.rd ms s cid mid ci r (srvDgOk q) $$
    [$Hp $Hdf $Hhdr $Hcall]
  iapply (hauth p ms aa s C.E ci cd (auth.mdTokenOf md) true r
    (dgPin s C.A ρ.rd) (dgResult s C.A ρ.rd (srvDgOk q)) 0) $$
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
  · iunfold dgResult at Hout
    icases Hout with ⟨HRd, Hl, Hout⟩
    icases Hout with (⟨%he, %c, #Hc, %hc⟩ | ⟨%he, #Hsafe⟩)
    · obtain ⟨rfl, hok⟩ := he
      ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
      ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbDowngradeResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold dgSlot dgPin
      iframe HRd Hl HD Herr HSo
      iintro -; simp only [pbDowngradeResponse]
      iexists c
      isplitr
      · iframe Hc; ipureintro; exact hc.2
      iapply Hpost
      ipureintro; exact hok
    · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbDowngradeResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold dgSlot dgPin
      iframe HRd Hl HD Herr HSo
      iintro %h; exact (he.2 h).elim
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    ihave #HSo := srvOutOk_other (pbDowngradeResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold dgSlot
    iframe Hpin HD Herr HSo
    iintro %h; exact (he.2 h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
