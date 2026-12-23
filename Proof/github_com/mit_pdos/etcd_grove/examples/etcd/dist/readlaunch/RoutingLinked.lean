/- Link the optional prefix of KV nodes to the original deployment. Only
   their entry points change. The orchestrators keep their original shares. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.StableLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.NodeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.readlaunch
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

def routedProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (p : GoString) (count n : Nat) : Expr :=
  match d.nodeList[n]? with
  | some (w, i, _) =>
    if w.kind = W64 0 ∧ i < count then nodeProg d n p else etcd_dist.nodeProg d n
  | none => etcd_dist.nodeProg d n

def stable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (p : GoString) (count : Nat) (σc σn : List state) (σp : state) :
    List (Expr × state) :=
  clients d σc ++ σn.mapIdx (fun n σ => (routedProg d p count n, σ)) ++ [(serveProg d p, σp)]

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions] [go_etcd_io.raft.v3.Assumptions]
variable [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] [ρ : RemoteGS]

theorem routeBoot (d : Deployment) (Hd : d.WellFormed) (p : GoString) (count : Nat)
    (σc σn : List state) (σp : state)
    (Γ : DistView) (hauth : Γ.auth = false) (hp : plainEndpoint p)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hV : Nonempty (client.WEnv etcdDistGF))
    (hfit : grpcRepliesFit) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hbl : ∀ σ ∈ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hbp : (extLocal Fs.fsExt σp.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (P : Nat → IProp etcdDistGF)
    (hw : ∀ j m, (clients d σc ++ nodeMachines d σn)[j]? = some m →
      DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (P j)) :
    ([∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, P j) ∗
        □ shared (G := G) (ρ := ρ) d p Γ ⊢
      ∃ Ps : Nat → IProp etcdDistGF,
        ⌜∀ (j : Nat) (m : Expr × state), (stable d p count σc σn σp)[j]? = some m →
          DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
        [∗list] j ↦ _m ∈ stable d p count σc σn σp, Ps j := by
  unfold stable
  refine addMachine _ _ _ (by simp [nodeMachines]) P _ ?_ ?_
  · intro j m hm
    have orig (h : (clients d σc ++ nodeMachines d σn)[j]? = some m) :
        DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2
          iprop(P j ∗ shared (G := G) (ρ := ρ) d p Γ) :=
      bootFrom (by iintro ⟨H, -⟩; iexact H) (hw j m h)
    by_cases hj : j < (clients d σc).length
    · apply orig
      rwa [List.getElem?_append_left hj] at hm ⊢
    rw [List.getElem?_append_right (Nat.le_of_not_lt hj), List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    let n := j - (clients d σc).length
    have hd (he : routedProg d p count n = etcd_dist.nodeProg d n) :
        DistBootWpSLT etcdThreads 0 etcdSteps (routedProg d p count n) σ
          iprop(P j ∗ shared (G := G) (ρ := ρ) d p Γ) := by
      apply orig
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj), nodeMachines, List.getElem?_mapIdx, hσ]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact he.symm
    change DistBootWpSLT _ _ _ (routedProg d p count n) σ _
    cases hl : d.nodeList[n]? with
    | none => exact hd (by simp [routedProg, hl])
    | some x =>
      obtain ⟨w, i, a⟩ := x
      by_cases hk : w.kind = W64 0 ∧ i < count
      · rw [show routedProg d p count n = nodeProg d n p by simp [routedProg, hl, hk]]
        have hn := Nat.lt_trans (List.getElem?_eq_some_iff.1 hl).1 (nodeList_length_lt Hd)
        refine bootFrom ?_ (nodeBoot d Hd n p w i a hn hl hk.1 Hfips σ (Hbl _ (List.mem_of_getElem? hσ)) ρ)
        iintro ⟨-, H⟩
        iapply (forNode d Hd p Γ hauth hp hAs hV n w i a hl hk.1) $$ H
      exact hd (by simp only [routedProg, hl, ite_eq_right hk])
  · refine bootFrom ?_ (serveBoot Γ d p hauth hfit Hfips σp Hbp)
    unfold shared
    iintro ⟨Hm, Hp, -⟩
    iframe Hm Hp

end Perennial.EtcdGrove.readlaunch
