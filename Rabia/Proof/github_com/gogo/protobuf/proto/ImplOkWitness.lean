/-
**Witnesses of gogo `proto`'s `implOk` axioms** (etcd-grove#94 N10, 2026-12-15): each `X.implSpec` of a
concrete model body, proved in every semantics instance with Lean's three axioms only, so that reading
the opaque `X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
Each model returns at once, registering nothing; the posts give back the package state the preconditions
lent (`ownGoState σ`), as the real functions do when they return (`proto/properties.go`: they write
only `proto`'s own registry maps, which no spec here describes).
-/
module

public import Rabia.Proof.github_com.gogo.protobuf.proto.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- `RegisterEnum`'s model: it returns. -/
theorem github_com.gogo.protobuf.proto.RegisterEnum.implOkMsgType_witness :
    github_com.gogo.protobuf.proto.RegisterEnum.implSpecMsgType (GF := GF)
      (λ: "typeName", λ: "unusedNameMap", λ: "valueMap", #() : val) := by
  intro σ nameMap valueMap
  wp_start as ⟨Hσ, _⟩
  iapply HΦ
  iexact Hσ

/-- `RegisterFile`'s model: it returns. -/
theorem github_com.gogo.protobuf.proto.RegisterFile.implOk_witness :
    github_com.gogo.protobuf.proto.RegisterFile.implSpec (GF := GF)
      (λ: "filename", λ: "fileDescriptor", #() : val) := by
  intro σ filename descriptor
  wp_start as Hσ
  iapply HΦ
  iexact Hσ

/-- `RegisterType`'s model: it returns. -/
theorem github_com.gogo.protobuf.proto.RegisterType.implOk_witness :
    github_com.gogo.protobuf.proto.RegisterType.implSpec (GF := GF)
      (λ: "x", λ: "name", #() : val) := by
  intro σ x name
  wp_start as ⟨_, Hσ⟩
  iapply HΦ
  iexact Hσ

end witnesses

end Perennial
