/-
`RegisterSafeRangeBucket` (`batch_tx.go:59`): `safeRangeBucketNames.Store(string(name), struct{}{})`. The
registry holds only `key` (`srRegOk`, the backend's package fact), so a registration is of `key`: its
one caller, `schema`'s `init`, registers the safe-range buckets of `AllBuckets`, `Key` alone (defrag plan
step 2, 2026-12-17). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `RegisterSafeRangeBucket(name)`, of the name `key`: returns, `name` unchanged. -/
abbrev backend.RegisterSafeRangeBucket.spec : Prop :=
  ∀ (name : GoSlice) (n : GoString) (dq : DFrac), n = go!"key" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ name ↦*{dq} n }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.RegisterSafeRangeBucket)) (Val #name))
  {{ RET #(); name ↦*{dq} n }}

end spec

end EtcdGrove
end Perennial
