/-
`os.nextRandom()` (`os/tempfile.go:22`: `strconv.FormatUint(uint64(uint32(runtime_rand())), 10)`), the
random part of `CreateTemp`'s names: the decimal digits (`internal.strconv.fmtUint`) of some number
below `2^32`. Proved in `Proof/os/nextRandom.lean`, over `runtime_rand` and Perennial's
`internal/strconv.FormatUint`. Lean-first.
-/
module

public import Code.os
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Perennial.Spec.internal.strconv.FormatUint
public import Proof.os.PkgInit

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
abbrev os.nextRandom.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.os }}
    (App (Val (@! os.nextRandom)) (Val #()))
  {{ (k : w64), RET #(internal.strconv.fmtUint k (W64 10)); ⌜k.toNat < 2 ^ 32⌝ }}

end spec

end EtcdGrove
end Perennial
