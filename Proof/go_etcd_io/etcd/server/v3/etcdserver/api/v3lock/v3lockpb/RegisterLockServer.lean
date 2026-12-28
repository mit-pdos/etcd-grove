/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3lock/v3lockpb/RegisterLockServer.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.RegisterLockServer
public import Spec.google_golang_org.grpc.Server__RegisterService

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.Assumptions]

theorem v3lockpb.RegisterLockServer.wp_proof
    (wp_RegisterService : grpc.Server.RegisterService.spec (GF := GF) (hG := hG)) :
    v3lockpb.RegisterLockServer.spec (GF := GF) (hG := hG) := by
  intro gs srv ics sics svcs regs sregs
  wp_start as ⟨Hs, %Hsn, %Hok⟩
  ihave #Hdesc := v3lockpb.lockDescs_of_init $$ Hpkg
  iunfold v3lockpb.lockDescs at Hdesc
  icases Hdesc with ⟨%mds, %sds, #Hd, %Hm, %Hs2⟩
  ihave #Hd := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ Hd
  obtain ⟨si, rfl, Himpl, Hte⟩ := Hok
  unfold v3lockpb.testEmbeddedIface at Hte
  have hr : descRegs go!"v3lockpb.Lock" mds (GoInterface.ok si) = v3lockpb.lockRegs (GoInterface.ok si) := by
    rw [v3rpc.descRegs_funcs _ mds [(go!"Lock", functions v3lockpb._Lock_Lock_Handler []), (go!"Unlock", functions v3lockpb._Lock_Unlock_Handler [])] _ Hm]
    rfl
  have hsr : descSRegs go!"v3lockpb.Lock" sds (GoInterface.ok si) = v3lockpb.lockSRegs (GoInterface.ok si) := by
    simp only [List.map_eq_nil_iff] at Hs2; subst Hs2; rfl
  have hn1 : mds.map (·.MethodName') = [go!"Lock", go!"Unlock"] := by
    have := congrArg (List.map (fun x : GoString × val => x.1)) Hm
    simpa [List.map_map, Function.comp_def] using this
  have hn2 : sds.map (·.StreamName') = [] := by
    have := congrArg (List.map (fun x : GoString × val × Bool × Bool => x.1)) Hs2
    simpa [List.map_map, Function.comp_def] using this
  have hfl : ∀ sd ∈ sds, sd.ClientStreams' = true ∨ sd.ServerStreams' = true := by
    intro sd hsd
    right
    have h := List.mem_map_of_mem (f := fun sd => (sd.StreamName', (#sd.Handler' : val), sd.ServerStreams', sd.ClientStreams')) hsd
    rw [Hs2] at h
    simp at h
    done
  wp_auto
  simp only [Hte]
  wp_auto
  wp_apply (wp_RegisterService gs _ (GoInterface.ok si) ics sics svcs regs sregs _ _ mds sds)
    $$ [Hs] as Hs
  · iframe; iframe #; ipureintro
    refine ⟨Hsn, ⟨_, si, rfl, rfl, Himpl⟩, ?_, hfl⟩
    unfold descNames; rw [hn1, hn2]; decide
  iapply HΦ
  rw [hr, hsr]
  iexact Hs

end proof

end EtcdGrove
end Perennial
