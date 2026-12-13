/- Lean-first (no Rocq counterpart).

**The restart mode is the born store's at the member** (I-B, I-S; data-r5 lead 12, 2026-12-13; ledger "`SrvStore`: the
live install over the store's interface"): `SrvLentAtEq` (the equations of `SrvLent.memOkS`) at the member's restart mode
`(seams …).modeAt s c0`, wherever its `Mem` holds, for the born store `bornSrvStore` at the member's names, its image
certificate the server's at the read names. What `memOkS` adds, the store's take and install laws and its commit
obligation, is step C of the live install. Linking tier (it reads `seams`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMBStore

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

/-- I-B, I-S. **The member's restart mode is the born store's** (`SrvLentAtEq`) at every server `s`, read names `γr`
and restart commit `c0` where the mode's `Mem` holds, at any ticket in flight, payload and commit obligation (step C's). -/
theorem seams_lentAtEq (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (Tkn : Fs.Ino → Fs.Ino → w64 → backend.Data → IProp etcdDistGF)
    (KB : backend.Data → backend.Data → IProp etcdDistGF) (icLaw : Cluster → Prop) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat),
      ((seams G π bl c d i L γw γd γf).modeAt s c0).Mem s γr nid c0 →
      SrvLentAtEq ((seams G π bl c d i L γw γd γf).modeAt s c0).Tk ((seams G π bl c d i L γw γd γf).modeAt s c0).Rm
        ((seams G π bl c d i L γw γd γf).modeAt s c0).Cb s γr nid
        (bornSrvStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLb c d bl) L γd γf
          (srvImageM γr.raft.raft) Tkn KB icLaw) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s γr nid c0 hM
  obtain ⟨-, -, ⟨r, hr⟩, hloc⟩ := hM
  refine ⟨fun γB I J a => rfl, rfl, rfl, ?_, fun j Dj => rfl, ?_⟩
  · rw [hr]; exact hloc
  · intro D' m hm
    exact bornSrvStore_idx _ _ _ _ _ _ _ _ _ _ _ D' m hm

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
