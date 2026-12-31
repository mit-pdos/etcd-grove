/- The Status RPC on the registered receiver (#101 items 4 and 10, d4-status-srv, 2026-12-21): the auth
wrapper's user check, then the inner `maintenanceServer.Status`, whose server calls run under the same
per-call loan as Defragment's (`defragCall`: a reader slot of `bemu` and its share of the live flag, which
`GetStorageVersion` and `Backend` need). Status never fails once the check passes; a refusal goes to the
wire's error continuation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDefragRPC
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Status
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authMaintenanceServer__Status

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

/-- **The server's calls of `Status`, for every version adapter over `s`** (persistent), under the
per-call loan `revRd E.γ true ∗ defragCall s E` (the server's `A.revR`), at the facts `L` of the learner flag. -/
def statusCalleeAt (s : Loc) (E : apply.AEnv GF) (L : Bool → Prop) : IProp GF :=
  iprop(□ ∀ va : Loc, structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s -∗
    v3rpc.statusCallee s va L iprop(mvcc.api.revRd E.γ true ∗ defragCall s E))

instance statusCalleeAt_persistent (s : Loc) (E : apply.AEnv GF) (L : Bool → Prop) :
    Persistent (statusCalleeAt (GF := GF) s E L) := by
  unfold statusCalleeAt; infer_instance

abbrev statusPin (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(A.revR ∗ defragCall s E)

/-- The inner method's answer: always a frozen response, whose header holds the header's ids `cid`,
`mid`, whose learner flag satisfies `L`, and whose downgrade info is absent or not enabled. -/
abbrev statusResult (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (cid mid : w64)
    (L : Bool → Prop) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(A.revR ∗ defragCall s E ∗ ⌜err = GoInterface.nil⌝ ∗
    ∃ c : StatusRespC, statusRespRoC resp c ∗
      ⌜(∃ h, c.header = some h ∧ h.clusterId = cid ∧ h.memberId = mid) ∧ L c.isLearner ∧
        ∀ di, c.downgradeInfo = some di → di.enabled = false⌝)

abbrev statusSlot (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(statusPin s A E ∗ E.RD)

/-- The table's Status entry: the answer says no downgrade is enabled (#102 item 10). -/
abbrev statusWireSpec : GrpcSpecMd (pbStatusRequest (GF := GF)) pbStatusResponse :=
  maintSpecMd (etcd_dist_client.etcdStatusSpecV (fun a => iprop(⌜statusNoDowngrade a⌝)))

abbrev statusHandler (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Status")
    (statusSlot s A E) statusWireSpec

theorem statusGuarded (hin : v3rpc.maintenanceServer.Status.spec (GF := GF))
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ms s va : Loc) (cid mid : w64) (L : Bool → Prop)
    (ci : GoInterfaceOk) (r : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.maintStatusFields ms s va ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      v3rpc.statusCallee s va L (statusPin s A E) ⊢
    v3rpc.guardedOk2 (authedRes E.authMode) (statusPin s A E) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"Status" ms (GoInterface.ok ci) r
      (statusResult s A E cid mid L) := by
  iintro ⟨#Hp, #Hf, #Hhdr, #Hcall⟩
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hr, HC⟩, HD, -⟩ HR
  iapply (hin ms s va A cid mid L (GoInterface.ok ci) r (defragCall s E)) $$
    [$Hp $Hf $Hhdr $Hr $HC $Hcall]
  inext
  iintro %resp %err Hout
  iapply HR
  iframe HD Hout

theorem statusHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.Status.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.Status.spec (GF := GF))
    (s p : Loc) (C : v3rpc.GrpcCfg GF) (ρ : ReqNames) (L : Bool → Prop)
    (hrev : C.A.revR = mvcc.api.revRd C.E.γ true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      □ statusCalleeAt s C.E L ∗ maintenanceAt s C p ⊢ statusHandler s C.A C.E p := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hcall, #Hm⟩
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, -, -, #Hhdr, -, -, %va, #Hsf⟩
  ihave #Haa : v3rpc.authAdminIs aa s C.E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact haa
  ihave #Hsf' := Hsf
  iunfold v3rpc.maintStatusFields at Hsf'
  icases Hsf' with ⟨-, -, -, -, -, -, #Hva⟩
  iunfold statusCalleeAt at Hcall
  ihave #Hcallee : v3rpc.statusCallee s va L (statusPin s C.A C.E) $$ []
  · unfold statusPin; rw [hrev]; iapply Hcall $$ %va Hva
  unfold statusHandler grpcHandlerOkMd
  iintro %q %Φ %Ψ %ci %cd %r !> %R ⟨⟨Hpin, HD⟩, #Hctx, #Hrc, #Hq, Hpre⟩ HR
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold statusWireSpec, maintSpecMd, etcd_dist_client.etcdStatusSpecV at Hspec
  icases Hspec with ⟨⟨-, Hpost⟩, #Hdeny⟩
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  ihave #Hguard := statusGuarded hin C.A C.E ms s va cid mid L ci r $$ [$Hp $Hsf $Hhdr $Hcallee]
  iapply (hauth p ms aa s C.E ci cd (auth.mdTokenOf md) true r
    (statusPin s C.A C.E) (statusResult s C.A C.E cid mid L) 0) $$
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
  · iunfold statusResult at Hout
    icases Hout with ⟨HRd, HC, %he, %c, #Hc, %hc⟩
    subst err
    ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
    ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    ihave #HSo := srvOutOk_other (pbStatusResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold statusSlot statusPin
    iframe HRd HC HD Herr HSo
    iintro -; simp only [pbStatusResponse]
    iexists c
    iframe Hc
    iapply Hpost
    ipureintro; exact hc.2.2
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    ihave #HSo := srvOutOk_other (pbStatusResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold statusSlot
    iframe Hpin HD Herr HSo
    iintro %h; exact (he.2 h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
