/- The authorizing wrapper calls the concrete store's hash method with the
wire continuations, while retaining the guard's own reader resource. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashKVRead
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__HashKV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceHash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authMaintenanceServer__HashKV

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

abbrev hashPin (γ : ServerRaftNames) (γk : KVNames) (A : v3rpc.KVAns GF)
    (md : GrpcMd) (r : Loc) (q : HashKVReqC)
    (Φ : HashKVRespC → IProp GF) (Ψ : GoString → IProp GF) : IProp GF :=
  iprop(hashKVReqCells r q ∗ levelTok 0 ∗ A.revR ∗
    maintSpecMd (etcdHashKVSpecV (hashAnswerOk γ γk)) md q Φ Ψ)

abbrev hashResult (A : v3rpc.KVAns GF) (q : HashKVReqC)
    (Φ : HashKVRespC → IProp GF) (Ψ : GoString → IProp GF)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(levelTok 0 ∗ A.revR ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ c : HashKVRespC, hashKVRespRoC resp c ∗ Φ c) ∨
     (⌜resp = null ∧ err ≠ GoInterface.nil ∧ q.revision ≠ W64 0⌝ ∗
      go_etcd_io.etcd.cache.v3.srvErrOk err ∗ □ ∀ d, Ψ d)))

/-- The embedded server retains its hasher and header. A call borrows
the slot carrying the store reader and a separate auth reader. -/
theorem hashGuarded (hin : v3rpc.maintenanceServer.HashKV.spec (GF := GF))
    (γ : ServerRaftNames) (γk : KVNames) (A : v3rpc.KVAns GF)
    (g : MvccName) (hrev : A.revR = mvccReaders g 1) (E : apply.AEnv GF)
    (ms s : Loc) (hs : GoInterface) (cid mid : w64) (ctx : GoInterface)
    (md : GrpcMd) (r : Loc) (q : HashKVReqC)
    (Φ : HashKVRespC → IProp GF) (Ψ : GoString → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      structFieldRef v3rpc.maintenanceServer go!"hasher" ms ↦□ hs ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      hashKVMethod γ γk g hs ⊢
    v3rpc.guardedOk2 (adminRes E.authMode) (hashPin γ γk A md r q Φ Ψ) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"HashKV" ms ctx r (hashResult A q Φ Ψ) := by
  iintro ⟨#Hp, #Hhs, #Hhdr, #Hm⟩
  iunfold hashKVMethod at Hm
  icases Hm with ⟨%ty, %v, %he, #Hcall⟩
  subst hs
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hq, Ht, Hr, Hspec⟩, HD, -⟩ HR
  iapply (hin ms s A cid mid ctx r q ty v
    (maintSpecMd (etcdHashKVSpecV (hashAnswerOk γ γk)) md q Φ Ψ) Φ Ψ) $$
    [$Hp $Hhs $Hhdr $Hq $Ht $Hr $Hspec]
  · unfold v3rpc.hashKVCallee
    rw [hrev]
    ispecialize Hcall $$ %md %q %Φ %Ψ
    iexact Hcall
  inext
  iintro %resp %err Hout
  iapply HR
  iframe HD Hout


abbrev hashSlot (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(levelTok 0 ∗ A.revR ∗ E.RD)

abbrev hashWireSpec (γ : ServerRaftNames) (γk : KVNames) :
    GrpcSpecMd (pbHashKVRequest (GF := GF)) pbHashKVResponse :=
  maintSpecMd (etcdHashKVSpecV (hashAnswerOk γ γk))

abbrev hashHandler (γ : ServerRaftNames) (γk : KVNames) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"HashKV")
    (hashSlot A E) (hashWireSpec γ γk)

/-- Both the inner call and the guard support the error continuation.
Only the successful branch has to establish the committed hash. -/
theorem hashHandler_of_method [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.HashKV.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.HashKV.spec (GF := GF))
    (γ : ServerRaftNames) (γk : KVNames) (A : v3rpc.KVAns GF)
    (g : MvccName) (hrev : A.revR = mvccReaders g 1) (E : apply.AEnv GF)
    (p ms aa s : Loc) (hs : GoInterface) (cid mid : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗
      structFieldRef v3rpc.maintenanceServer go!"hasher" ms ↦□ hs ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      hashKVMethod γ γk g hs ⊢ hashHandler γ γk A E p := by
  iintro ⟨#Hp, #Hams, #Haa, #Hhs, #Hhdr, #Hm⟩
  unfold hashHandler grpcHandlerOkMd
  iintro %q %Φ %Ψ %ci %cd %r !> %R ⟨⟨Ht, Hr, HD⟩, #Hctx, #Hrc, #Hq, Hpre⟩ HR
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold hashWireSpec, maintSpecMd at Hspec
  icases Hspec with ⟨Hspec, #Hdeny⟩
  isimp only [pbHashKVRequest] at Hq
  iunfold hashKVReqRoC at Hq
  icases Hq with ⟨-, #Hq, -, -⟩
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hlb
  ihave #Hguard := hashGuarded hin γ γk A g hrev E ms s hs cid mid
    (GoInterface.ok ci) md r q Φ Ψ $$ [$Hp $Hhs $Hhdr $Hm]
  iapply (hauth p ms aa s E ci cd (auth.mdTokenOf md) true r
    (hashPin γ γk A md r q Φ Ψ) (hashResult A q Φ Ψ) 0) $$
    [$Hp $Hams $Haa $Hlb $Hlib $HD $Hguard Hspec Ht Hr]
  · isplitr
    · iunfold mvcc.txnCtx; iright; iexact Hctx
    isplitr
    · iintro !> -; iexact Htok
    isplitr
    · iintro !> %h; cases h
    unfold hashPin maintSpecMd
    iframe Hq Ht Hr Hspec Hdeny
  inext
  iintro %resp %err ⟨HD, Hout⟩
  iunfold v3rpc.guardOutC at Hout
  icases Hout with (Hout | ⟨%he, ⟨-, Ht, Hr, -⟩, %e0, -, ⟨-, #Hsafe⟩, -⟩)
  · iunfold hashResult at Hout
    icases Hout with ⟨Ht, Hr, Hout⟩
    icases Hout with (⟨%he, Hout⟩ | ⟨%he, #Hsafe, -⟩)
    · subst err
      ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
      ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbHashKVResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold hashSlot
      iframe Ht Hr HD Herr HSo
      iintro -; simp only [pbHashKVResponse]; iexact Hout
    · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbHashKVResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold hashSlot
      iframe Ht Hr HD Herr HSo
      iintro %h; exact (he.2.1 h).elim
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    ihave #HSo := srvOutOk_other (pbHashKVResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold hashSlot
    iframe Ht Hr HD Herr HSo
    iintro %h; exact (he.2 h).elim


/-- Keep the executable method on the value actually returned by the
constructor. The same store invariant supplies both the constructor's
isMvcc and the call's atomic read. -/
theorem new_hash_handler [ErrorStringLeaf]
    (hnew : v3rpc.NewMaintenanceServer.hashSpec (GF := GF))
    (hin : v3rpc.maintenanceServer.HashKV.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.HashKV.spec (GF := GF))
    (hp : persistent.law (GF := GF)) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A : v3rpc.KVAns GF) (E : apply.AEnv GF)
    (hrev : A.revR = mvccReaders E.γ 1)
    (γs : srvApi.KVSNames) (s lg0 wsl : Loc) (hn : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.raftKV s A ∗ srvCfgFieldAddr s go!"Logger" ↦□ lg0 ∗
        srvKVAddr s ↦□ v3rpc.wsIface wsl ∗ srvAuthAt s E ∗ zapLoggerOrNil lg0 ∗
        hashStoreInv (v3rpc.wsIface wsl) E.γ γr γs }}
      (App (App (Val (@! v3rpc.NewMaintenanceServer)) (Val #s)) (Val #hn))
    {{ (v : GoInterface), RET #v; ∃ p : Loc,
        ⌜v = interface.mkOk (go.GoType.PointerType v3rpc.authMaintenanceServer.ty) #p⌝ ∗
        hashHandler γ γk A E p }} := by
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) (v3rpc.wsIface wsl) E.γ γr false γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp _ _ _ _ _
  haveI := hp.1 (v3rpc.wsIface wsl) E.γ
  iintro %R ⟨#Hp, #Hraft, #Hlg, #Hkv, #Hauth, #Hlog, #Hinv⟩ HR
  ihave #Hmv : isMvcc (v3rpc.wsIface wsl) E.γ $$ []
  · icases Hinv with ⟨Hinv, -⟩
    iunfold srvApi.kvStoreInv at Hinv
    icases Hinv with ⟨Hmv, -⟩
    iexact Hmv
  iapply (hnew s A lg0 wsl hn E.γ) $$ []
  · iframe #
  inext
  iintro %v ⟨%p, %ms, %aa, %hs, %cid, %mid, %hv, #Hams, %haa, #Hag, #Hhs, #Hstore, #Hhdr, -⟩
  ihave #Hm := hashKVMethod_of_store hp γ γk γr hm (v3rpc.wsIface wsl) E.γ γs hs $$ [$Hinv $Hstore]
  iapply HR
  iexists p
  isplitr
  · ipureintro; exact hv
  iapply hashHandler_of_method hin hauth γ γk A E.γ hrev E p ms aa s hs cid mid
  iunfold v3rpc.authAdminIs
  iframe #
  ipureintro; exact haa

end Perennial.EtcdGrove.CorruptionCheck

end
