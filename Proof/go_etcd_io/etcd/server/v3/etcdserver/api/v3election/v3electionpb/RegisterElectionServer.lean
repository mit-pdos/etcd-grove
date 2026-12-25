/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3election/v3electionpb/RegisterElectionServer.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.RegisterElectionServer
public import Spec.google_golang_org.grpc.Server__RegisterService

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3election

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Assumptions]

theorem v3electionpb.RegisterElectionServer.wp_proof
    (wp_RegisterService : grpc.Server.RegisterService.spec (GF := GF) (hG := hG)) :
    v3electionpb.RegisterElectionServer.spec (GF := GF) (hG := hG) := by
  intro gs srv ics sics svcs regs sregs
  wp_start as ⟨Hs, %Hsn, %Hok⟩
  ihave #Hdesc := v3electionpb.electionDescs_of_init $$ Hpkg
  iunfold v3electionpb.electionDescs at Hdesc
  icases Hdesc with ⟨%mds, %sds, #Hd, %Hm, %Hs2⟩
  ihave #Hd := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ Hd
  obtain ⟨si, rfl, Himpl, Hte⟩ := Hok
  unfold v3electionpb.testEmbeddedIface at Hte
  have hr : descRegs go!"v3electionpb.Election" mds (GoInterface.ok si) = v3electionpb.electionRegs (GoInterface.ok si) := by
    rw [v3rpc.descRegs_funcs _ mds [(go!"Campaign", functions v3electionpb._Election_Campaign_Handler []), (go!"Proclaim", functions v3electionpb._Election_Proclaim_Handler []), (go!"Leader", functions v3electionpb._Election_Leader_Handler []), (go!"Resign", functions v3electionpb._Election_Resign_Handler [])] _ Hm]
    rfl
  have hsr : descSRegs go!"v3electionpb.Election" sds (GoInterface.ok si) = v3electionpb.electionSRegs (GoInterface.ok si) := by
    have h2 : sds.map (fun sd => (sd.StreamName', (#sd.Handler' : val))) =
        [(go!"Observe", functions v3electionpb._Election_Observe_Handler [])].map (fun x : GoString × GoFunc => (x.1, (#x.2 : val))) := by
      have := congrArg (List.map (fun x : GoString × val × Bool × Bool => (x.1, x.2.1))) Hs2
      simpa [List.map_map, Function.comp_def] using this
    rw [v3rpc.descSRegs_funcs _ sds [(go!"Observe", functions v3electionpb._Election_Observe_Handler [])] _ h2]
    rfl
  have hn1 : mds.map (·.MethodName') = [go!"Campaign", go!"Proclaim", go!"Leader", go!"Resign"] := by
    have := congrArg (List.map (fun x : GoString × val => x.1)) Hm
    simpa [List.map_map, Function.comp_def] using this
  have hn2 : sds.map (·.StreamName') = [go!"Observe"] := by
    have := congrArg (List.map (fun x : GoString × val × Bool × Bool => x.1)) Hs2
    simpa [List.map_map, Function.comp_def] using this
  have hfl : ∀ sd ∈ sds, sd.ClientStreams' = true ∨ sd.ServerStreams' = true := by
    intro sd hsd
    right
    have h := List.mem_map_of_mem (f := fun sd => (sd.StreamName', (#sd.Handler' : val), sd.ServerStreams', sd.ClientStreams')) hsd
    rw [Hs2] at h
    simp at h
    exact h.2.2.1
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
