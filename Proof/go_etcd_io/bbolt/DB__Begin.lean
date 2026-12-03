/-
The proof of `Spec/go_etcd_io/bbolt/DB__Begin.lean` (U5, `notes/bbolt-proof-plan.md`): the
internal `DB.Begin_err.spec` (the same function), its error branch's `fmtErrorOk` dropped.
-/
module

public import Spec.go_etcd_io.bbolt.DB__Begin
public import Proof.go_etcd_io.bbolt.DB__Begin_err

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem DB.Begin.wp_proof
    (wp_Begin_err : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.Begin_err.spec (GF := GF) (hG := hG)) :
    DB.Begin.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc db γ w Q
  exact wp_Begin_err nc db γ w Q

end proof

end bbolt
end EtcdGrove
end Perennial
