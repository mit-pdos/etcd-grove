-- The copy for the part `KvRaft/` of `Proof/unique/PkgInit.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The package-initialization fact of `unique` (translated from its model, `models/unique`): `handles` holds a map for
good, protected by `handlesMu`, from the `box` of each value that was made a handle of to its canonical pointer, whose
content never changes. The keys a map of `any` keys is reasoned about with are of a fixed kind (`MapKeys`), here
`net/netip`'s `addrDetail`, the one type the translated code makes handles of.
-/
module
public import GeneratedProof.unique
public import KvRaft.GeneratedProof.net.netip
public import Perennial.Proof.sync.Base

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- `any(box[addrDetail]{d})`. -/
abbrev unique.detailKey [GooseExts] [GoGlobalContext] (d : net.netip.addrDetail) : GoInterface :=
  interface.mkOk (unique.box.ty net.netip.addrDetail.ty) #(⟨d⟩ : unique.box net.netip.addrDetail)

/-- The keys of `handles`: boxed `addrDetail`s. -/
@[reducible] def unique.detailKeys [GooseExts] [GoGlobalContext] : MapKeys GoInterface :=
  ⟨fun i => ∃ d, i = unique.detailKey d⟩

namespace unique
section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- `p` is the canonical pointer of `d`: it holds `d` for good. -/
def handleOf (p : Loc) (d : net.netip.addrDetail) : IProp GF :=
  typedPointsto p d DFrac.discard

instance handleOf_persistent (p : Loc) (d : net.netip.addrDetail) : Persistent (handleOf (GF := GF) p d) := by
  unfold handleOf; infer_instance

attribute [local instance high] unique.detailKeys in
/-- What `handlesMu` protects: every entry of the map at `mref` is a value and its canonical pointer. -/
def handlesInv (mref : Loc) : IProp GF :=
  iprop(∃ m : GMap GoInterface GoInterface, mref ↦$ m ∗
    □ ∀ (d : net.netip.addrDetail) (v : GoInterface), ⌜m !! (unique.detailKey d) = some v⌝ →
      ∃ p : Loc, ⌜v = interface.mkOk (go.GoType.PointerType net.netip.addrDetail.ty) #p⌝ ∗ handleOf p d)

attribute [local instance high] unique.detailKeys in
theorem handlesInv_empty (mref : Loc) :
    (mref ↦$ (∅ : GMap GoInterface GoInterface) : IProp GF) ⊢ handlesInv mref := by
  unfold handlesInv
  iintro Hm
  iexists ∅
  iframe Hm
  imodintro
  iintro %d %v %h
  rw [GMap.lookup_empty] at h
  cases h

/-- The package's fact (the file header). -/
def handlesInit : IProp GF :=
  iprop(∃ (mref : Loc) (γ : _), typedPointsto (globalAddr handles) mref DFrac.discard ∗
    sync.isMutex γ (globalAddr handlesMu) (handlesInv mref))

instance handlesInit_persistent : Persistent (handlesInit (GF := GF)) := by unfold handlesInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.unique :=
  define_is_pkg_init handlesInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.unique :=
  build_get_is_pkg_init_wf

theorem handlesInit_access : isPkgInit (PROP := IProp GF) pkg_id.unique ⊢ handlesInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.unique

end def_
end unique
end Perennial
