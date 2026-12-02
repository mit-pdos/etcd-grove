/- Lean-first (no Rocq counterpart).

#68 H2b: `antithesis.Client`'s proof: `WellFormed(d)` (true), then the kit's `hraftnet.Client`.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Client
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.WellFormed
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Client

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft.examples.hraftnet (HCluster clusterSS drawInv idInv seqOwn regR)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)] [NaInvG GF]

set_option goose.wp.extras true

theorem Client.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF))
    (wp_Client : github_com.hashicorp.raft.examples.hraftnet.Client.spec (GF := GF) (hG := hG)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro K v D c N hD hwf hc hN
  rcases D with ⟨kit, coll, pv⟩
  simp only at hD
  subst hD
  wp_start as ⟨#Hmu, Hun, #Hd, %Hss, #Hdi, #Hid, Hseq, #Has, #Hra, %Hbud⟩
  wp_auto
  wp_apply (wp_WellFormed v ⟨K.D, coll, pv⟩) $$ []
  · iframe #
  rw [decide_eq_true hwf]
  (try wp_auto)
  ihave #Hk := Hd
  iunfold hraft_ant.deployRepr at Hk
  icases Hk with ⟨#Hkit, -⟩
  wp_apply (wp_Client K v.Cluster' c N hc hN) $$ [$Hmu $Hun $Hseq] as ⟨⟩
  iframe #
  ipureintro; exact ⟨Hss, Hbud⟩

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
