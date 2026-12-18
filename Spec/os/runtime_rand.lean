/-
`os.runtime_rand()` (`os/tempfile.go:19-20`: `//go:linkname runtime_rand runtime.rand`, no Go body),
which `nextRandom` calls: some `uint64`. Its model is trusted (`TrustedCode/os.lean`: `ArbitraryInt`,
as Perennial's `math.rand.runtime_rand.impl`); the spec is proved over it
(`Proof/os/runtime_rand.lean`). Lean-first.
-/
module

public import Code.os
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.runtime_rand.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! os.runtime_rand)) (Val #()))
  {{ (x : w64), RET #x; True }}

end spec

end EtcdGrove
end Perennial
