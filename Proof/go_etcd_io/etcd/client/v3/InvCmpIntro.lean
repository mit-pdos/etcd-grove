/-
**The introduction laws of `compareUnionAt`** (#37 IRR step 2a-ii, laws first, 2026-12-05, pb37-h-irrlaws): a
comparison's operand, as its target reads it: no member (the operand zero), or the member of its target's kind. So
that a client (the IRR bridge, `apply/IrrDecoded.lean`) unfolds none of it. In a module of its own, so that
`InvCmp`'s importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCmp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **No member**: the operand zero. -/
theorem compareUnionAt_nil (m : CmpModel) (hn : m.num = W64 0) (hv : m.val = []) :
    ⊢ compareUnionAt (GF := GF) interface.nil m := by
  unfold compareUnionAt
  cases m.target
  all_goals
    isplitr
    · ipureintro; first | exact hn | exact hv
    ileft; ipureintro; first | exact ⟨rfl, hv⟩ | exact ⟨rfl, hn⟩

open Iris.ProofMode in
/-- **A `Value` member**, for a `value` comparison. -/
theorem compareUnionAt_value (m : CmpModel) (w : Loc) (vsl : GoSlice) (ht : m.target = .value)
    (hn : m.num = W64 0) :
    structFieldRef etcdserverpb.Compare_Value go!"Value" w ↦□ vsl ∗ vsl ↦*□ m.val ⊢
      compareUnionAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #w) m := by
  unfold compareUnionAt
  rw [ht]
  iintro ⟨#H, #HB⟩
  isplitr
  · ipureintro; exact hn
  iright; iexists w, vsl; iframe H HB; ipureintro; trivial

open Iris.ProofMode in
/-- **A `Version` member**, for a `version` comparison. -/
theorem compareUnionAt_version (m : CmpModel) (w : Loc) (ht : m.target = .version) (hv : m.val = []) :
    structFieldRef etcdserverpb.Compare_Version go!"Version" w ↦□ m.num ⊢
      compareUnionAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #w) m := by
  unfold compareUnionAt
  rw [ht]
  iintro #H
  isplitr
  · ipureintro; exact hv
  iright; iexists w; iframe H; ipureintro; trivial

open Iris.ProofMode in
/-- **A `CreateRevision` member**, for a `create` comparison. -/
theorem compareUnionAt_create (m : CmpModel) (w : Loc) (ht : m.target = .create) (hv : m.val = []) :
    structFieldRef etcdserverpb.Compare_CreateRevision go!"CreateRevision" w ↦□ m.num ⊢
      compareUnionAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #w) m := by
  unfold compareUnionAt
  rw [ht]
  iintro #H
  isplitr
  · ipureintro; exact hv
  iright; iexists w; iframe H; ipureintro; trivial

open Iris.ProofMode in
/-- **A `ModRevision` member**, for a `mod` comparison. -/
theorem compareUnionAt_mod (m : CmpModel) (w : Loc) (ht : m.target = .mod) (hv : m.val = []) :
    structFieldRef etcdserverpb.Compare_ModRevision go!"ModRevision" w ↦□ m.num ⊢
      compareUnionAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #w) m := by
  unfold compareUnionAt
  rw [ht]
  iintro #H
  isplitr
  · ipureintro; exact hv
  iright; iexists w; iframe H; ipureintro; trivial

open Iris.ProofMode in
/-- **A `Lease` member**, for a `lease` comparison. -/
theorem compareUnionAt_lease (m : CmpModel) (w : Loc) (ht : m.target = .lease) (hv : m.val = []) :
    structFieldRef etcdserverpb.Compare_Lease go!"Lease" w ↦□ m.num ⊢
      compareUnionAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #w) m := by
  unfold compareUnionAt
  rw [ht]
  iintro #H
  isplitr
  · ipureintro; exact hv
  iright; iexists w; iframe H; ipureintro; trivial

end laws

end EtcdGrove
end Perennial
