/- The restart mode keeps the same timer pin while the ticket bound advances.
The store retains that pin when it takes the old backend for replacement. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- An ordinary batch preserves the pin and the server's directory field. -/
theorem memberPinned_mono (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (p : GName) (s : Loc) (c0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s c0).TkMono := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γB I J k k' hle
  simp only [memberPinnedSeam, RestartSeam.modeAt]
  iintro ⟨Ht, Hdd⟩
  isplitr [Hdd]
  · iapply memberPinned_mono_ticket c d bl i L γd γf δ p γB I J k k' hle $$ Ht
  iexact Hdd

/-- Pinning changes only the tickets. The selected store still supplies the
same directory, image, removal and receipt facts. -/
theorem memberPinned_eq (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (p : GName) (ic : Cluster → Prop) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat),
      let M := (memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s c0
      M.Mem s γr nid c0 →
      SrvLentAtEq M.Tk M.Rm M.Cb s γr nid (memberPinnedStore c d bl i L γd γf δ ic p) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s γr nid c0 M hM
  obtain ⟨-, hrm, hcb, hloc, himg, hidx⟩ :=
    memberSelected_eq c d bl i π a L γw γd γf δ ic s γr nid c0 hM
  exact ⟨fun _ _ _ _ => rfl, hrm, hcb, hloc, himg, hidx⟩

/-- The snapshot arm installs a replacement in the same pinned store. -/
abbrev memberPinInst (p : GName) : SelInst (GF := etcdDistGF) :=
  fun δ L _ γd γf S => ∃ ic : Cluster → Prop, S = memberPinnedStore c d bl i L γd γf δ ic p

/-- Every server described by this mode has a store with the same pin and
the commit obligation for its cluster. -/
theorem memberPinned_memOkSI (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (p : GName) (s : Loc) (j : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s j).memOkSI
      (memberPinInst c d bl i p δ L γw γd γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s' γr nid c0 hM
  have hM' := hM
  obtain ⟨rfl, rfl, ⟨r, hr⟩, -⟩ := hM'
  refine ⟨memberPinnedStore c d bl i L γd γf δ (fun cl => cl = c.γ.cl) p,
    ⟨memberPinned_eq c d bl i π a L γw γd γf δ p _ s' γr nid c0 hM,
      take_of_pinned L _ c0 (memberPinned_take c d bl i L γd γf δ _ p c0), _, rfl⟩, ?_, rfl⟩
  show γr.raft.raft.cl = c.γ.cl
  rw [hr]

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
