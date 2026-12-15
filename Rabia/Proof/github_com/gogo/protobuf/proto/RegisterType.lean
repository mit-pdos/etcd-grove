/-
**Trust boundary** (etcd-grove#94 N10, 2026-12-15: an `opaque` body pinned by the `Assumptions`, the axiom `RegisterType.implOk` over it, `ImplOk.lean`, witness `ImplOkWitness.lean`; until then this file's axiom over the table entry; dsv-fix4, mit-pdos/etcd-grove#49 fix 4): `proto.RegisterType(x, name)` on an `x` that is not the `nil` interface (Go panics on it,
`reflect.Zero(nil)`), holding the program's package state: it writes `protoTypedNils` and
`revProtoTypes` and returns (a duplicate name is logged, not a panic).
Until dsv-fix4 a field of rabia's statement premise `github_com.gogo.protobuf.proto.Hyps`
(`Spec.lean`, whose header argues the preconditions from gogo/protobuf v1.3.2's
`proto/properties.go`); the statement is the field verbatim. `proto` is translated names only in
the part. Review: `notes/axiom-review/dsv-fix4/gogo-proto-register.md`.
-/
module

public import Rabia.Proof.github_com.gogo.protobuf.proto.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section ax
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- From the trust-boundary axiom `github_com.gogo.protobuf.proto.RegisterType.implOk` (`ImplOk.lean`) on the body
the `Assumptions` pin the entry to (etcd-grove#94 N10, 2026-12-15; until then this was the axiom). -/
theorem github_com.gogo.protobuf.proto.RegisterType.wp_proof [github_com.gogo.protobuf.proto.Assumptions] :
  ∀ (σ : GMap GoString Bool) (x : GoInterface) (name : GoString),
    {{ ⌜x ≠ interface.nil⌝ ∗ (ownGoState σ : IProp GF) }}
      (App (App (Val #(functions github_com.gogo.protobuf.proto.RegisterType [])) (Val #x))
        (Val #name))
    {{ RET #(); ownGoState σ }} := by
  simp only [func_unfold]
  exact github_com.gogo.protobuf.proto.RegisterType.implOk

end ax

end Perennial
