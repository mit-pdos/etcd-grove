/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92; branch `robust-scaffold/2026-12-09`, not for landing).** The defs of today's slot realization
(`SlotRealize.lean`) that the defs-tier realizations (`RestartLaws.lean`, `CompRealize.lean`, `CompImgPieces.lean`)
share: the facade's protocol state at an abstract state (`slotProto`: R1-slot (a)), the directory state `NewServer`
sees (`slotDirOf`), and the two namespace inclusions in (2)'s mask. Moved out of the linking `SlotRealize` so that the
defs-tier modules import no linking module (`etc/tier-check.py`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur)

section proto
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A first start's protocol state**: raft's initial durable state, the vacancy, the snapshot map (empty) and the
registry (empty, at `γm`). -/
def slotProtoF (C : MemberCl) (id : w64) (γm : GName) : IProp GF :=
  iprop(raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id ∗
    (∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) ∗
    ghostMapAuth γm 1 (∅ : GMap Loc MemStorNamesRec))

/-- **An image's protocol state** (R1-slot ruling (a)): raft's durable state at the abstract image's `S`, the vacancy
and the registry (at `γm`). Not the snapshot map: at an image it is inside `snapDirKeep`'s invariant (R1-slot's
remaining half, `SCAFFOLD.md`). -/
def slotProtoI (C : MemberCl) (id : w64) (γm : GName) (S : RaftState) : IProp GF :=
  letI : MemStorReg GF := ⟨γm⟩
  iprop(raftState C.γ.cl id S ∗ nodeVacant C.γ.cl id ∗ ∃ M : GMap Loc MemStorNamesRec, memStorRegAuth M)

/-- The protocol state, by the abstract state's case. -/
def slotProto (C : MemberCl) (id : w64) (γm : GName) : MemberDur → IProp GF
  | .fresh => slotProtoF C id γm
  | .image w => slotProtoI C id γm w.S

/-- (D26 (b) S1, #92 7609291060, E 7610259402, d26b 2026-12-11) **The robust line's first-start protocol state**:
`slotProtoF` less the snapshot map. The map's authority is the data store's (`dataIdleFresh`'s rows, beside the raw
snapshot directory a peer's snapshot can fill before the birth, D6) and the member invariant's while booted
(`compX.unborn`, from `dataBootF`'s outcome); `slotProtoF` keeps it for `I_slot`, whose disk has no data store. -/
def compProtoF (C : MemberCl) (id : w64) (γm : GName) : IProp GF :=
  iprop(raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id ∗ ghostMapAuth γm 1 (∅ : GMap Loc MemStorNamesRec))

/-- (S1) The robust line's protocol state, by the abstract state's case: `compProtoF` at `.fresh`, `slotProtoI` at an
image (as `slotProto`). -/
def compProto (C : MemberCl) (id : w64) (γm : GName) : MemberDur → IProp GF
  | .fresh => compProtoF C id γm
  | .image w => slotProtoI C id γm w.S

end proto

section dir
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The directory state `NewServer` sees at an abstract state: a first start's at `.fresh`, at the cluster's peers'
contexts `ctxs` (C3: `bootstrap`'s first-start contract is at the cluster's contexts), a crash image's at an image. -/
def slotDirOf (ctxs : List (List w8)) : MemberDur → DirState → Prop
  | .fresh, .fresh cs => cs = ctxs
  | .image _, .crashed _ => True
  | _, _ => False

end dir

/-- The WAL invariant's namespace is in (2)'s mask (`srvKeepFirst_alloc`'s). -/
theorem walN_sub_robustMask : (↑WalFs.walN : CoPset) ⊆ ⊤ \ ↑memberRobustN := by
  unfold WalFs.walN memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "walfs" ≠ "etcdMemberRobust") p ⟨hp, h'⟩⟩

/-- The identifier cluster's namespace is in (2)'s mask (`idKeyFact_pfxOk`'s, `memberRestartFacts_alloc`'s). -/
theorem idClusterN_sub_robustMask : (↑idClusterN : CoPset) ⊆ ⊤ \ ↑memberRobustN := by
  unfold idClusterN memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "idutil_cluster" ≠ "etcdMemberRobust") p ⟨hp, h'⟩⟩

end Robust
end etcd_dist
end EtcdGrove
end Perennial
