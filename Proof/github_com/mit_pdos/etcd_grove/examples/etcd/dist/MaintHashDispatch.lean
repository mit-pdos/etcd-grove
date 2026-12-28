/- Dispatch the Maintenance hash over the server's registered unary chain. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashRPC
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_HashKV_Handler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt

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

abbrev hashReceiver (p : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType v3rpc.authMaintenanceServer.ty) #p

abbrev hashRun (γ : ServerRaftNames) (γk : KVNames) (p : Loc)
    (ics : List GoFunc) : IProp GF :=
  grpcRunOkMd (@! etcdserverpb._Maintenance_HashKV_Handler) (hashReceiver p) ics (hashWireSpec γ γk)

/-- The interceptors lend the level-0 token to the method. Keep the
logging reader in the frame so both resources go back on either outcome. -/
theorem hashRun_of_handler
    (hun : etcdserverpb._Maintenance_HashKV_Handler.spec (GF := GF))
    (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (hrev : A.revR = mvccReaders E.γ 1)
    (s p : Loc) (il im iu : GoFunc) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      hashHandler γ γk A E p ∗ srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢ hashRun γ γk p [il, im, iu] := by
  iintro ⟨#Ppb, #Hh, #Hil, #Him, #Hiu, #Hb, #Hr⟩
  let S : IProp GF := iprop(A.revR ∗ E.RD)
  let Rs : List (IProp GF) := [srvLgReader s, iprop(True), levelTok 0]
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] Rs $$ []
  · unfold Rs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  have equiv : iprop(S ∗ [∗list] R ∈ Rs, R) ⊣⊢ iprop(hashSlot A E ∗ srvLgReader s) := by
    have h : ([∗list] R ∈ Rs, R) ⊣⊢ iprop(srvLgReader s ∗ True ∗ levelTok 0 ∗ emp) := .rfl
    unfold S hashSlot
    constructor
    · iintro ⟨⟨Ha, Hd⟩, Hrs⟩
      icases h.1 $$ Hrs with ⟨Hl, -, Ht, -⟩
      iframe
    · iintro ⟨⟨Ht, Ha, Hd⟩, Hl⟩
      iframe Ha Hd
      iapply h.2; iframe
  ihave #Hh' := grpcHandlerOkMd_slot _ _ _ _ _ equiv.1 equiv.2 $$ Hh
  iapply srvRunOk_of_pools s E γr _ _ _ _ HL $$ [$Hb $Hr]
  imodintro
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Hbundle, #Hctx, #Hrc, Hdec, #Hch, Hspec⟩ HΨ
  iunfold srvRunBundle at Hbundle
  icases Hbundle with ⟨Ht, Hl, ⟨Hlead, Hd⟩, Ha, Hread, Hbe⟩
  ihave #Hblank : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.HashKVRequest) -∗
      (pbHashKVRequest (GF := GF)).blank l) $$ []
  · iintro !> %l H; simp only [pbHashKVRequest]; iexact H
  ihave #HQ : iprop(□ ∀ l : Loc, (pbHashKVRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.HashKVRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (hun pbHashKVRequest pbHashKVResponse (hashWireSpec γ γk)
    ⟨go.GoType.PointerType v3rpc.authMaintenanceServer.ty, #p⟩ S [il, im, iu] Rs
    v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.maint_impl) $$
    [$Ppb $Hblank $Hh' $Hics $HQ $Hctx $Hrc $Hdec $Hch $Hspec Ha Hd Hl Ht]
  · iapply equiv.2
    unfold hashSlot
    rw [hrev]
    iframe
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  ihave ⟨⟨Ht, Ha, Hd⟩, Hl⟩ := equiv.1 $$ [$HS $HRs]
  iapply HΨ
  iframe Hres Hed
  unfold srvRunBundle
  isimp only [hrev] at Ha
  iframe

/-- Use the exact registered tuple, including the receiver, to discharge
every dispatch of this name. HashKV allows refusal. -/
theorem hashServed_of_run (γ : ServerRaftNames) (γk : KVNames)
    (p : Loc) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs)
    (hReq : grpcReqModelOf GF etcdserverpb.HashKVRequest.ty = some pbHashKVRequestT)
    (hRep : grpcRepModelOf GF etcdserverpb.HashKVResponse.ty = some pbHashKVResponseT) :
    hashRun (GF := GF) γ γk p ics ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Maintenance/HashKV"
        (.unary ⟨hashKVReqWire, hashKVRespWire, hashWireSpec γ γk, false⟩) := by
  have hmem : (go!"/etcdserverpb.Maintenance/HashKV",
      functions etcdserverpb._Maintenance_HashKV_Handler [], hashReceiver p) ∈ regs := by
    obtain ⟨_, _, h, -⟩ := hregs
    rw [h]
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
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
  iexists pbHashKVRequestT, pbHashKVResponseT, hashWireSpec γ γk, false
  isplitr
  · ipureintro; exact ⟨hReq, hRep, rfl⟩
  rw [ite_eq_right (by decide : ¬ false = true)]
  simp only [pbHashKVRequestT, pbHashKVResponseT]
  iunfold hashRun at Hrun
  iexact Hrun

end Perennial.EtcdGrove.CorruptionCheck

end
