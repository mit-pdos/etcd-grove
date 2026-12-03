/-
`proto.growcap(oldcap, wantcap)` (protobuf-go's `proto/encode.go:238-256`, unchanged in the model): for
`0 ≤ oldcap < wantcap` (the only way `modelMarshal` calls it, when the buffer does not fit), a capacity
at least `wantcap`, whatever the overflows of `oldcap*2` and of the `+= newcap/4` loop (a non-positive
`newcap` falls back to `wantcap`). Termination is not claimed (a partial-correctness triple). #37 stage
S3c2; Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto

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

/-- See the file header. -/
abbrev proto.growcap.spec : Prop :=
  ∀ (oldcap wantcap : w64), 0 ≤ sint.Z oldcap → sint.Z oldcap < sint.Z wantcap →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
    (App (App (Val (@! google_golang_org.protobuf.proto.growcap)) (Val #oldcap)) (Val #wantcap))
  {{ (n : w64), RET #n; ⌜sint.Z wantcap ≤ sint.Z n⌝ }}

end spec

end EtcdGrove
end Perennial
