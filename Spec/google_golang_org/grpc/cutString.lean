/-
`cutString(p)` (the grpc model's `model_wire.go`; `readHeaderBlock`'s loop calls it): a
length-prefixed string split off the read-only bytes `q` of `p` (fewer than `2^32` of them: the
model adds the length to 4 as a `uint32`). It returns `(s, rest, true)` with `cutStr q = some (s, R)`
(`Proof/google_golang_org/grpc/InvGrpcRead.lean`) and `rest` read-only at `R`; or `ok = false`, exactly
when `cutStr q = none`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRead
public import Perennial.Proof.encoding.binary.PtrMethods

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.cutString.spec : Prop :=
  ∀ (p : GoSlice) (q : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ p ↦*□ q ∗ ⌜q.length < 2 ^ 32⌝ }}
    (App (Val (@! google_golang_org.grpc.cutString)) (Val #p))
  {{ (s : GoString) (rest : GoSlice) (ok : Bool), RET (PairV (PairV #s #rest) #ok);
      (⌜ok = false ∧ cutStr q = none⌝) ∨
      (∃ R : List w8, ⌜ok = true ∧ cutStr q = some (s, R)⌝ ∗ rest ↦*□ R) }}

end spec

end EtcdGrove
end Perennial
