/-
`hex.EncodeToString(src)` (`encoding/hex`, names only here; go1.27.3 `hex.go`): some string, `src`
read and kept. A trust-boundary axiom (`Proof/encoding/hex/EncodeToString.lean`; pr-nocrash/etcd-22953:
rafthttp's snapshot digest hex-encodes the payload's SHA-256 sum). Lean-first.
-/
module

public import Proof.encoding.hex.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `hex.EncodeToString(src)`: a string; `src` read, at any fraction, and kept. -/
abbrev hex.EncodeToString.spec : Prop :=
  ∀ (src : GoSlice) (dq : DFrac) (d : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.hex ∗ src ↦*{dq} d }}
    (App (Val (@! _root_.Perennial.encoding.hex.EncodeToString)) (Val #src))
  {{ (s : GoString), RET #s; src ↦*{dq} d }}

end spec

end EtcdGrove
end Perennial
