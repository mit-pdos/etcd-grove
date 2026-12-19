/-
`namespace.prefixInterval(pfx, key, end)` (`client/v3/namespace/util.go`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws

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
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

/-- `prefixInterval(pfx, key, end)` returns fresh slices: the key `pfx ++ key`, and the range end `nsEndGo pfx
end` (Go's: `goPfxEnd pfx` for the from-key end `[0]`, which is `GetPrefixRangeEnd`'s only under `nsPfxOk`,
`issues/etcd-namespace-prefix-ff-fromkey-panic.md`), `nil` for an empty end. The
lengths fit Go's `int` (`make`'s). -/
abbrev prefixInterval.spec : Prop :=
  ∀ (pfx : GoString) (ksl esl : GoSlice) (key e : GoString) (dk de : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗ ksl ↦*{dk} key ∗
      esl ↦*{de} e ∗ ⌜pfx.length + key.length < 2 ^ 63 ∧ pfx.length + e.length < 2 ^ 63⌝ }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.«namespace».prefixInterval)) (Val #pfx)) (Val #ksl))
      (Val #esl))
  {{ (k' e' : GoSlice), RET (PairV #k' #e'); ksl ↦*{dk} key ∗ esl ↦*{de} e ∗ k' ↦* (pfx ++ key) ∗
      e' ↦* nsEndGo pfx e ∗ ⌜e = [] → e' = slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial
