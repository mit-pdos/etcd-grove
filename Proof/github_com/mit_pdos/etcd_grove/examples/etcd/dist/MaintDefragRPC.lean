/- Call the real Defragment method behind its admin guard. All loans
return even if auth refuses or the backend returns an error. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDefragPool
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Defragment
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authMaintenanceServer__Defragment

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


abbrev defragPin (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(A.revR ∗ defragCall s E)

abbrev defragResult (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(A.revR ∗ defragCall s E ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ c : DefragRespC, defragRespRoC resp c) ∨
     (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

abbrev defragSlot (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(defragPin s A E ∗ E.RD)

abbrev defragWireSpec : GrpcSpecMd (pbDefragmentRequest (GF := GF)) pbDefragmentResponse :=
  maintSpecMd etcdDefragSpecV

abbrev defragHandler (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Defragment")
    (defragSlot s A E) defragWireSpec

theorem defragGuarded (hin : v3rpc.maintenanceServer.Defragment.spec (GF := GF))
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ms s : Loc) (cid mid : w64)
    (ci : GoInterfaceOk) (r : Loc) (hn : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.maintFields ms s hn ∗ v3rpc.healthNotifierIs hn ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      □ v3rpc.defragCallee s (defragPin s A E) ⊢
    v3rpc.guardedOk2 (adminRes E.authMode) (defragPin s A E) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"Defragment" ms (GoInterface.ok ci) r
      (defragResult s A E) := by
  iintro ⟨#Hp, #Hf, #Hn, #Hhdr, #Hcall⟩
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hr, HC⟩, HD, -⟩ HR
  iapply (hin ms s A cid mid (GoInterface.ok ci) r hn (defragCall s E)) $$
    [$Hp $Hf $Hn $Hhdr $Hr $HC $Hcall]
  inext
  iintro %resp %err Hout
  iapply HR
  iframe HD Hout

theorem defragHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.Defragment.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.Defragment.spec (GF := GF))
    (s p : Loc) (C : v3rpc.GrpcCfg GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      □ v3rpc.defragCallee s (defragPin s C.A C.E) ∗ maintenanceAt s C p ⊢ defragHandler s C.A C.E p := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hcall, #Hm⟩
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, -, -, #Hhdr, #Hfields, #Hnot, -⟩
  ihave #Haa : v3rpc.authAdminIs aa s C.E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact haa
  unfold defragHandler grpcHandlerOkMd
  iintro %q %Φ %Ψ %ci %cd %r !> %R ⟨⟨Hpin, HD⟩, #Hctx, #Hrc, #Hq, Hpre⟩ HR
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold defragWireSpec, maintSpecMd, etcdDefragSpecV at Hspec
  icases Hspec with ⟨⟨-, Hpost⟩, #Hdeny⟩
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  ihave #Hguard := defragGuarded hin C.A C.E ms s cid mid ci r hn $$
    [$Hp $Hfields $Hnot $Hhdr $Hcall]
  iapply (hauth p ms aa s C.E ci cd (auth.mdTokenOf md) true r
    (defragPin s C.A C.E) (defragResult s C.A C.E) 0) $$
    [$Hp $Hams $Haa $Hlb $Hlib $HD $Hguard $Hpin]
  · isplitr
    · iunfold mvcc.txnCtx; iright; iexact Hctx
    isplitr
    · iintro !> -; iexact Htok
    iintro !> %h; cases h
  inext
  iintro %resp %err ⟨HD, Hout⟩
  iunfold v3rpc.guardOutC at Hout
  icases Hout with (Hout | ⟨%he, Hpin, %e0, -, ⟨-, #Hsafe⟩, -⟩)
  · iunfold defragResult at Hout
    icases Hout with ⟨HRd, HC, Hout⟩
    icases Hout with (⟨%he, %c, #Hc⟩ | ⟨%he, #Hsafe⟩)
    · subst err
      ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
      ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbDefragmentResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold defragSlot
      unfold defragPin
      iframe HRd HC HD Herr HSo
      iintro -; simp only [pbDefragmentResponse]
      iexists c
      iframe Hc
      have hel : (∀ a : DefragRespC, Φ a) ⊢ Φ c := forall_elim c
      iapply hel $$ Hpost
    · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbDefragmentResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold defragSlot
      unfold defragPin
      iframe HRd HC HD Herr HSo
      iintro %h; exact (he.2 h).elim
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    ihave #HSo := srvOutOk_other (pbDefragmentResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold defragSlot
    iframe Hpin HD Herr HSo
    iintro %h; exact (he.2 h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
