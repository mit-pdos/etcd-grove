/-
The proof of `Spec/google_golang_org/protobuf/proto/modelEmptyBytesLease.lean`: the receiver is not
nil (`PbModelIsNil`), so the result is `emptyBuf[:]`, of length 0.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelEmptyBytesLease
public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelIsNil

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

/-- A slice of length and capacity 0 holds no element: the nil slice, or an empty array's. -/
theorem ownSlice_len0 (s : GoSlice) (hl : s.len = 0) (hc : s.cap = 0) :
    ⊢ (s ↦* ([] : List w8) : IProp GF) := by
  by_cases hp : s.ptr = null
  · have : s = slice.nil := by
      cases s; simp only at hp hl hc; subst hp hl hc; rfl
    subst this
    exact ownSlice_nil _
  · iapply ownSlice_empty (DFrac.own 1) s (by rw [hl]; rfl) (by rw [hc]; decide)
    iapply array_empty _ _ hp

theorem proto.modelEmptyBytesLease.wp_proof
    (wp_IsNil : leasepb.Lease.PbModelIsNil.spec (GF := GF) (hG := hG)) :
    proto.modelEmptyBytesLease.spec (GF := GF) (hG := hG) := by
  intro l hl
  wp_start
  wp_auto
  wp_apply wp_IsNil
  simp only [decide_eq_false hl]
  wp_auto
  iapply HΦ
  iapply ownSlice_len0 <;> rfl

end proof

end EtcdGrove
end Perennial
