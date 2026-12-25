/-
**The one call `SetFromMap`'s proof does not have a spec for** (p2-su-gate, 2026-12-24), stated as a law, not
proved, a hypothesis of `etcdmain`'s linked results: `fmt.Sprintf("feature gates: %v", f.enabled)`
(`pkg/featuregate/feature_gate.go:246`). `f.enabled` is an `atomic.Value` passed by value, a struct whose field holds
the map of the features set. Go prints it by reflection (`printValue`: the struct's field, the interface, the map
with its keys sorted), calls no method (the field is unexported) and only reads the map, which nothing writes.

Perennial's `fmt` cannot run it: `printValue` calls `reflect.Value.Field`, whose model is stuck on an in-range
field, and past that `internal/fmtsort.Sort`, stuck on a map (`notes/perennial-changes.md`). So with today's model
the law does not hold (by reading the model, not shown in Lean), and a theorem that takes it says nothing yet; what
it checks is that this call is all that is missing. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `fmt.Sprintf("feature gates: %v", v)` of an `atomic.Value` `v` holding a read-only `map[Feature]bool` returns some
string. -/
abbrev featuregate.sprintfEnabled.law : Prop :=
  ∀ (em : Loc) (sl : GoSlice) (E : GMap GoString Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ em ↦$□ E ∗
      sl ↦* [interface.mkOk _root_.Perennial.sync.atomic.Value.ty
        #({ v' := interface.mkOk featuregate.enabledTy #em } : _root_.Perennial.sync.atomic.Value)] }}
    (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #(go!"feature gates: %v"))) (Val #sl))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
