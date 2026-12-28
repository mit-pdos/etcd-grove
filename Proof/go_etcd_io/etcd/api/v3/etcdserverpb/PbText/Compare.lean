/-
What the text of a `*etcdserverpb.Compare` reads (`PbModelTextFields`, `String`), its `TargetUnion` oneof
included, and a bound on the text's length. By hand: `etc/gen-pbtext-proofs.py` has no oneofs.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrUf
public import Proof.google_golang_org.protobuf.proto.UfWire
public import Net.Proof.models_lab.pbtext.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The `TargetUnion` `u`: nil, or a wrapper of one of the five members, read-only; `bv` the bytes of a `Value`. -/
def Compare.unionRo (u : GoInterface) (bv : List w8) : IProp GF :=
  iprop(⌜u = interface.nil⌝ ∨
    (∃ (w : Loc) (x : w64), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #w⌝ ∗
      w.[etcdserverpb.Compare_Version, go!"Version"] ↦□ x) ∨
    (∃ (w : Loc) (x : w64), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #w⌝ ∗
      w.[etcdserverpb.Compare_CreateRevision, go!"CreateRevision"] ↦□ x) ∨
    (∃ (w : Loc) (x : w64), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #w⌝ ∗
      w.[etcdserverpb.Compare_ModRevision, go!"ModRevision"] ↦□ x) ∨
    (∃ (w : Loc) (x : GoSlice), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #w⌝ ∗
      w.[etcdserverpb.Compare_Value, go!"Value"] ↦□ x ∗ x ↦*□ bv) ∨
    (∃ (w : Loc) (x : w64), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #w⌝ ∗
      w.[etcdserverpb.Compare_Lease, go!"Lease"] ↦□ x))

instance Compare.unionRo_persistent (u : GoInterface) (bv : List w8) : Persistent (Compare.unionRo (GF := GF) u bv) := by
  unfold Compare.unionRo; infer_instance

/-- **What the text of the `*etcdserverpb.Compare` `l` reads, the text at most `k` bytes**: its exported fields and its
unknown fields, read-only, the latter well-formed. -/
def Compare.textRoK (l : Loc) (k : Nat) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (b3 bv b5 uf : List w8),
    (∃ f : w32, l.[etcdserverpb.Compare, go!"Result"] ↦□ f) ∗
    (∃ f : w32, l.[etcdserverpb.Compare, go!"Target"] ↦□ f) ∗
    (∃ f : GoSlice, l.[etcdserverpb.Compare, go!"Key"] ↦□ f ∗ f ↦*□ b3) ∗
    (∃ u : GoInterface, l.[etcdserverpb.Compare, go!"TargetUnion"] ↦□ u ∗ Compare.unionRo u bv) ∗
    (∃ f : GoSlice, l.[etcdserverpb.Compare, go!"RangeEnd"] ↦□ f ∗ f ↦*□ b5) ∗
    EtcdPb.pbUfRo etcdserverpb.Compare l uf ∗ ⌜WFields 10001 uf⌝ ∗
    ⌜220 + 6 * b3.length + 6 * bv.length + 6 * b5.length + 64 * uf.length ≤ k⌝)

instance Compare.textRoK_persistent (l : Loc) (k : Nat) : Persistent (Compare.textRoK (GF := GF) l k) := by
  unfold Compare.textRoK; infer_instance

/-- **What the text of the `*etcdserverpb.Compare` `l` reads.** -/
def Compare.textRo (l : Loc) : IProp GF := iprop(∃ k, Compare.textRoK l k)

instance Compare.textRo_persistent (l : Loc) : Persistent (Compare.textRo (GF := GF) l) := by
  unfold Compare.textRo; infer_instance

end defs

end EtcdGrove
end Perennial
