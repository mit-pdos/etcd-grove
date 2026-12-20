/- Lean-first. I-B, I-S, I-L. At the member, the run ticket bounds the store
ceiling and the live take is proved by bornSrvStore_take. The remaining
store operation is the live install on its concrete in-flight ticket. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTake

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsStoreLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-S, I-B, I-L. The remaining operation at both member constructors.
The running half is inside bornTaken and the store keeps the crash row. -/
abbrev bornInstall : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γr : ReadNames),
    (∃ r : GName, γr.raft.raft = { c.γ with reg := r }) →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvStore.install.law (bornSrvStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i) L γd γf
      (srvImageM γr.raft.raft)
      (bornTaken (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (seamLbStar c d i L γf))
      (fun cl => cl = c.γ.cl))

/-- I-B, I-S, I-L. The fresh and restart paths share the proved live take. -/
theorem seams_memOkS (π : NetProtoGS) (hInstall : bornInstall c d bl i) :
    ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (s : Loc) (j : Nat),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ((seams G π bl c d i L γw γd γf).modeAt s j).memOkS := by
  intro L γw γd γf s j
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s' γr nid c0 hM
  have hM' := hM
  obtain ⟨rfl, rfl, hreg, -⟩ := hM'
  let Tkn := bornTaken (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (seamLbStar c d i L γf)
  have hI := hInstall L γd γf γr hreg
  have heq : srvImageM (GF := etcdDistGF) γr.raft.raft = image c d bl L := by
    obtain ⟨r, hr⟩ := hreg
    rw [hr]; rfl
  have hT := bornSrvStore_take (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i)
    L γd γf (fun cl => cl = c.γ.cl) c0
  rw [← heq] at hT
  refine ⟨bornSrvStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i) L γd γf
      (srvImageM γr.raft.raft) Tkn (fun cl => cl = c.γ.cl), ⟨?_, hT, hI⟩, ?_, rfl⟩
  · exact seams_lentAtEq c d bl i π L γw γd γf Tkn (fun cl => cl = c.γ.cl) s' γr nid c0 hM
  · obtain ⟨r, hr⟩ := hreg
    show γr.raft.raft.cl = c.γ.cl
    rw [hr]

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
