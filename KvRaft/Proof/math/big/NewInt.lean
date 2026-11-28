-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/math/big/NewInt.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/proof_big_NewInt.v`.
-/
module

public import KvRaft.Spec.math.big.NewInt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Proved in Perennial (`Perennial.Proof.math.big`). -/
theorem big.NewInt.wp_proof : big.NewInt.spec (GF := GF) (hG := hG) := by
  intro x
  iintro %Φ _ HΦ
  iapply _root_.Perennial.math.big.wp_NewInt x $$ [] HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
