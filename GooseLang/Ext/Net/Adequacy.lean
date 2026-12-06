/-
The closed list of extensions of a networked program over TCP (`[netExt, reflectExt, clockExt]`, `netExts`: Go's reflection, stateless, last), its
semantics, ghost state and crash interpretation, and ghost state `netGF` for it: what a
distributed program's adequacy theorem (`goose_dist_crash_adequacy`, Perennial's
`DistAdequacy.lean`) is instantiated with.

**A crash** keeps the network's ghost state, as the network itself (it is global). A node's
local ghost state after a crash (`net_crash_interp`) has the same universal camera and fresh ghost
maps of listeners and of their addresses, empty, as the crash leaves the node's listeners
(`Impl.lean`'s `crash`); `crashStart` gives nothing.

**Start resources**: the network's (`netStart`: every valid address's pending set, empty), and a
node's listeners (none, for a node that starts with none).
-/
module

public import Perennial.GooseLang.Ext.Reflect.CrashInterp
public import Perennial.GooseLang.Ext.Clock.CrashInterp
public import Perennial.GooseLang.DistAdequacy
public import GooseLang.Ext.Net.Specs

@[expose] public section

noncomputable section

namespace Perennial
namespace Net

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- A crash: the node's listeners' ghost map made anew (empty). -/
instance net_crash_interp : ExtCrashInterp netExt where
  crashStart _ _ := iprop(emp)
  local_crash _ _ hL σ σ' h := by
    obtain rfl := (show σ' = { σ with lis := ∅ } from h)
    letI := hL.allG
    unfold ExtInterp.localCtx net_interp netLocalCtx
    simp only
    iintro -
    imod ghost_map_alloc_empty (K := w64) (V := GoString × Bool) with ⟨%γ, H⟩
    imod ghost_map_alloc_empty (K := w64) (V := GoString) with ⟨%γa, Ha⟩
    imodintro
    iexists (⟨hL.allG, γ, γa⟩ : NetLocalGS _)
    have he : lisAddrs (∅ : GMap w64 (GoString × Bool)) = ∅ := by
      apply GMap.ext; intro k; unfold lisAddrs; rw [GMap.lookup_fmap]; rfl
    simp only
    rw [he]
    iframe H Ha

/-- The extensions of a networked program over TCP. Last, Go's reflection (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls), as for every Go program. -/
@[reducible] def netExts : GooseExts := ⟨[netExt, reflectExt, clockExt]⟩

attribute [local instance] netExts

@[reducible] def netExtsSemantics : GooseSemantics := ⟨(net_semantics, reflect_semantics, clock_semantics, ⟨⟩)⟩

@[reducible] def netExtsInterp : GooseInterp := ⟨(net_interp, reflect_interp, clock_interp, ⟨⟩)⟩

attribute [local instance] netExtsSemantics netExtsInterp

@[reducible] def netExtsCrashInterp : GooseCrashInterp := ⟨(net_crash_interp, reflect_crash_interp, clock_crash_interp, ⟨⟩)⟩

attribute [local instance] netExtsCrashInterp

set_option linter.defProp false in
@[reducible] def netExts_hasNet : HasExt netExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

set_option linter.defProp false in
/-- The programs have Go's reflection extension (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls; by computation). -/
@[reducible] def netExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

set_option linter.defProp false in
/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
@[reducible] def netExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] netExts_hasNet netExts_hasReflect netExts_hasClock

/-- Ghost state for a networked program over TCP: one slot for each camera that `GooseGpreS`
needs for `[netExt]` (the extension needs only the universal camera, `AllG`, at slot 0), so that a
client's adequacy theorem need not assume any. -/
noncomputable def netGF : BundledGFunctors := fun
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool)⟩
  | _ => ⟨constOF Unit⟩

noncomputable instance netGpreS : GooseGpreS netGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (⟨allGOfSlot 0 rfl⟩, (), (allGOfSlot 0 rfl), PUnit.unit)
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section start
variable [GoGlobalContext] {GF : BundledGFunctors}

/-- The global start resources of `[netExt]`: the pending sets. -/
theorem net_globalStart [G : GooseGlobalGS .hasLC GF] (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢ netStart (extGlobalGS netExt) (extGlobal netExt g) :=
  sep_elim_left

/-- The local start resources of `[netExt]` for a node: its listeners. -/
theorem net_localStart [L : GooseLocalGS GF] (σ : ExtsLocalState exts) :
    extsLocalStart (GF := GF) σ ⊢ lisStart (extLocalGS netExt (L := L)) (extLocal netExt σ) :=
  sep_elim_left

end start

end Net
end Perennial
