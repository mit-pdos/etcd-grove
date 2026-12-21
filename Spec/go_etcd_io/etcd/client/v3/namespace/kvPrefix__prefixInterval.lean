/-
`(*kvPrefix).prefixInterval(key, end)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- `kv.prefixInterval(key, end)` is `prefixInterval(kv.pfx, key, end)`. -/
abbrev kvPrefix.prefixInterval.spec : Prop :=
  ∀ (kv : Loc) (q : GoString) (ksl esl : GoSlice) (key e : GoString) (dk de : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      ksl ↦*{dk} key ∗ esl ↦*{de} e ∗ ⌜q.length + key.length < 2 ^ 63 ∧ q.length + e.length < 2 ^ 63⌝ }}
    (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"prefixInterval")) (Val #ksl)) (Val #esl))
  {{ (k' e' : GoSlice), RET (PairV #k' #e'); ksl ↦*{dk} key ∗ esl ↦*{de} e ∗ k' ↦* (q ++ key) ∗
      e' ↦* nsEndGo q e ∗ ⌜e = [] → e' = slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial
