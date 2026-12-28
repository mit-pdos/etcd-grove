/- The complete Defragment RPC on the registered receiver. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDefragRPC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegisteredLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Defragment_Handler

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

abbrev defragRun (p : Loc)
    (ics : List GoFunc) : IProp GF :=
  grpcRunOkMd (@! etcdserverpb._Maintenance_Defragment_Handler) (hashReceiver p) ics defragWireSpec

theorem defragRun_of_handler
    (hun : etcdserverpb._Maintenance_Defragment_Handler.spec (GF := GF))
    (γr : ReadNames) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (hrev : A.revR = revRd E.γ true)
    (s p : Loc) (il im iu : GoFunc) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      defragHandler s A E p ∗ srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ∗ srvVerPool s E ⊢ defragRun p [il, im, iu] := by
  iintro ⟨#Ppb, #Hh, #Hil, #Him, #Hiu, #Hb, #Hr, #Hv⟩
  let S : IProp GF := iprop(mvccRevSlots E.γ 1 ∗ defragCall s E ∗ E.RD)
  let Rs : List (IProp GF) := [srvLgReader s, iprop(True), levelTok 0]
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] Rs $$ []
  · unfold Rs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  have hrs : ([∗list] R ∈ [srvLgReader (GF := GF) s, iprop(True), levelTok 0], R) ⊣⊢
      iprop(srvLgReader s ∗ True ∗ levelTok 0 ∗ emp) := .rfl
  have equiv : iprop(S ∗ [∗list] R ∈ Rs, R) ⊣⊢ iprop(defragSlot s A E ∗ srvLgReader s) := by
    unfold S defragSlot defragPin
    rw [hrev]
    constructor
    · iintro ⟨⟨Hs, Hc, Hd⟩, Hrs⟩
      icases (maintRs_iff s E.γ).1 $$ [$Hs $Hrs] with ⟨Hr, Hl⟩
      iframe
    · iintro ⟨⟨⟨Hr, Hc⟩, Hd⟩, Hl⟩
      icases (maintRs_iff s E.γ).2 $$ [$Hr $Hl] with ⟨Hs, Hrs⟩
      iframe
  ihave #Hh' := grpcHandlerOkMd_slot _ _ _ _ _ equiv.1 equiv.2 $$ Hh
  iapply defragRunOk_of_pools s E γr _ _ _ _ HL $$ [$Hb $Hr $Hv]
  imodintro
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Hbundle, #Hctx, #Hrc, Hdec, #Hch, Hspec⟩ HΨ
  iunfold defragBundle at Hbundle
  icases Hbundle with ⟨Ht, Hl, ⟨Hlead, Hd⟩, ⟨Hq, Hread, Hbe⟩, Hlive⟩
  iunfold srvReqReader at Hq
  icases Hq with ⟨Hg, Ha⟩
  ihave #Hblank : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.DefragmentRequest) -∗
      (pbDefragmentRequest (GF := GF)).blank l) $$ []
  · iintro !> %l H; simp only [pbDefragmentRequest]; iexact H
  ihave #HQ : iprop(□ ∀ l : Loc, (pbDefragmentRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.DefragmentRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.DefragmentRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (hun pbDefragmentRequest pbDefragmentResponse defragWireSpec
    ⟨go.GoType.PointerType v3rpc.authMaintenanceServer.ty, #p⟩ S [il, im, iu] Rs
    v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.maint_impl) $$
    [$Ppb $Hblank $Hh' $Hics $HQ $Hctx $Hrc $Hdec $Hch $Hspec Ha Hd Hl Ht Hlive]
  · unfold S; iframe Ha Hd Hlive
    unfold Rs
    iapply hrs.2; iframe
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  unfold S
  icases HS with ⟨Ha, Hlive, Hd⟩
  unfold Rs
  icases hrs.1 $$ HRs with ⟨Hl, -, Ht, -⟩
  iapply HΨ
  iframe Hres Hed
  unfold defragBundle srvReqReader
  iframe

/-- Use the exact registered tuple, including the receiver, to discharge
every dispatch of this name. Defragment allows refusal. -/
theorem defragServed_of_run
    (p : Loc) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs)
    (hReq : grpcReqModelOf GF etcdserverpb.DefragmentRequest.ty = some pbDefragmentRequestT)
    (hRep : grpcRepModelOf GF etcdserverpb.DefragmentResponse.ty = some pbDefragmentResponseT) :
    defragRun (GF := GF) p ics ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Maintenance/Defragment"
        (.unary ⟨defragReqWire, defragRespWire, defragWireSpec, false⟩) := by
  have hmem : (go!"/etcdserverpb.Maintenance/Defragment",
      functions etcdserverpb._Maintenance_Defragment_Handler [], hashReceiver p) ∈ regs := by
    obtain ⟨_, _, h, -⟩ := hregs
    rw [h]
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨_, _, _, _, _, hnd⟩ := hregs
  iintro #Hrun
  simp only [grpcServesEnt]
  isplitr
  · ipureintro
    intro hs
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map.2 ⟨_, hmem, rfl⟩) _ hs rfl
  iintro %mh %srv %hin
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs _ _ mh _ srv hnd hmem hin
  iexists pbDefragmentRequestT, pbDefragmentResponseT, defragWireSpec, false
  isplitr
  · ipureintro; exact ⟨hReq, hRep, rfl⟩
  rw [ite_eq_right (by decide : ¬ false = true)]
  simp only [pbDefragmentRequestT, pbDefragmentResponseT]
  iunfold defragRun at Hrun
  iexact Hrun

/-- The server uses the same interceptor chain and live receiver as HashKV.
The backend call uses a reader with the live flag from the version pool. -/
theorem defrag_served_at [HasExt reflectExt] [ErrorStringLeaf]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (ρ : ReqNames) (s pm : Loc) (C : v3rpc.GrpcCfg GF)
    (E : apply.AEnv GF) (wl : Option KVWl)
    (hA : C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none)
    (hE : C.E = E) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ v3rpc.defragCallee s iprop(revRd E.γ true ∗ defragCall s E) ∗ maintenanceAt s C pm ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ∗ srvVerPool s E ⊢
    grpcServesEnt [il, im, iu] sics regs sregs go!"/etcdserverpb.Maintenance/Defragment"
      (.unary ⟨defragReqWire, defragRespWire, defragWireSpec, false⟩) := by
  subst E
  have hrev : C.A.revR = revRd C.E.γ true := by rw [hA]; exact v3rpc.srvKVAnsM_revR ..
  iintro ⟨#Hp, #Hreq, #Hread, #Hcall, #Hm, #Hil, #Him, #Hiu, #Hb, #Hr, #Hv⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hcall' : iprop(□ v3rpc.defragCallee s (defragPin s C.A C.E)) $$ []
  · unfold defragPin; rw [hrev]; iexact Hcall
  ihave #Hh := defragHandler_of_registered v3rpc.maintenanceServer.wp_Defragment
    v3rpc.authMaintenanceServer.wp_Defragment s pm C ρ $$
    [$Hp $Hreq $Hread $Hcall' $Hm]
  ispecialize Him $$ %v3rpc.learnerReqOk
  iapply defragServed_of_run pm _ sics regs sregs q pw ql pc pa hregs
    pbDefragmentRequestT_reg pbDefragmentResponseT_reg
  iapply defragRun_of_handler etcdserverpb._Maintenance_Defragment_Handler.wp_proof
    ρ.rd C.A C.E hrev s pm il im iu HL
  iframe #

end Perennial.EtcdGrove.CorruptionCheck

end
