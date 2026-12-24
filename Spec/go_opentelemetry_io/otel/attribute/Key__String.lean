/-
`Key.String(v)` of otel's `attribute` (`key.go`): the key-value pair of the key and the string `v` (real
start-up's initializers, 2026-12-24). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.attribute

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
variable [package_sem : go_opentelemetry_io.otel.«attribute».Assumptions]

/-- See the file header. No premise: a package's variable initializers call it. -/
abbrev «attribute».Key.String.spec : Prop :=
  ∀ (k v : GoString),
  {{ (True : IProp GF) }}
    (App (Val #(methods go_opentelemetry_io.otel.«attribute».Key.ty go!"String" #k)) (Val #v))
  {{ (kv : go_opentelemetry_io.otel.«attribute».KeyValue), RET #kv; ⌜kv.Key' = k ∧ kv.Value'.stringly' = v⌝ }}

end spec

end EtcdGrove
end Perennial
