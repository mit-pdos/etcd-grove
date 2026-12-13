/- Lean-first (no Rocq counterpart).

**W06's `hloan` from the born store's two laws** (I-B, I-S, I-L; T3-open lead 7, 2026-12-13; #92 7670811971):
`X04.restart_after_snapshot`'s `hloan` is `SrvLent.memOkS` at the member's restart mode `(seams …).modeAt s j`. Wherever
that mode's `Mem` holds (at its own server and commit, the raft names up to the registry, the snapshot location the
store's), `memOkS` asks for a store `S` with the equations (`SrvLentAtEq`, data-r5's `seams_lentAtEq` at
`bornSrvStore`), the store's take and install laws, and its commit obligation at the read names' cluster. Here the
obligation is the cluster's equation `(· = c.γ.cl)` (data-r5 lead 13: the born store's commit obligation travels in
its ticket in flight) and is proved from `Mem`; the two laws are the named interface `bornStoreLaws.law`, data-r5's
step C (the born counterparts of `dataLiveTake` and of the rename/open/durable steps), at any ticket in flight `Tkn`
the store chooses. `seams_memOkS` is then `hloan` exactly. Linking tier (it reads `seams`). -/
module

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

/-- I-B, I-S, I-L. **The born store's two laws at the member** (named interface; owner data-r5, step C of the live
install): at every generation `L`, store names `γd γf`, read names `γr` whose raft names are the member's up to the
registry, and raft restart commit `c0`, some ticket in flight `Tkn` with which the born store at the member
(`bornSrvStore`, image certificate the server's at the read names, commit obligation the cluster's equation) has the
live take law at `c0` and the install law. -/
abbrev bornStoreLaws.law : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γr : ReadNames) (c0 : Nat),
    (∃ r : GName, γr.raft.raft = { c.γ with reg := r }) →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∃ Tkn : Fs.Ino → Fs.Ino → w64 → backend.Data → IProp etcdDistGF,
      SrvStore.take.law (bornSrvStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLb c d bl) L γd γf
        (srvImageM γr.raft.raft) Tkn (fun cl => cl = c.γ.cl)) c0 ∧
      SrvStore.install.law (bornSrvStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLb c d bl) L γd γf
        (srvImageM γr.raft.raft) Tkn (fun cl => cl = c.γ.cl))

/-- I-B, I-S, I-L. **`memOkS` at the member's restart mode** (W06's `hloan`, in `X04.restart_after_snapshot`'s form),
from the born store's two laws: the equations by `seams_lentAtEq`, the commit obligation from `Mem`'s raft names. -/
theorem seams_memOkS (π : NetProtoGS) (hlaws : bornStoreLaws.law c d bl i) :
    ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (s : Loc) (j : Nat),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ((seams G π bl c d i L γw γd γf).modeAt s j).memOkS := by
  intro L γw γd γf s j
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s' γr nid c0 hM
  have hM' := hM
  obtain ⟨rfl, rfl, hreg, -⟩ := hM'
  obtain ⟨Tkn, hT, hI⟩ := hlaws L γd γf γr c0 hreg
  refine ⟨bornSrvStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLb c d bl) L γd γf
      (srvImageM γr.raft.raft) Tkn (fun cl => cl = c.γ.cl), ⟨?_, hT, hI⟩, ?_⟩
  · exact seams_lentAtEq c d bl i π L γw γd γf Tkn (fun cl => cl = c.γ.cl) s' γr nid c0 hM
  · obtain ⟨r, hr⟩ := hreg
    show γr.raft.raft.cl = c.γ.cl
    rw [hr]

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
