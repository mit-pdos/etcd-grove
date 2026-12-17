/-
`isRegisteredSafeRangeBucket` (`batch_tx.go:63`): `_, ok := safeRangeBucketNames.Load(string(name));
return ok`. The registry holds only `key` (`srRegOk`), so a registered name is `key`, the one safe-range
bucket (defrag plan step 2, 2026-12-17). Lean-first (no Rocq counterpart).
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

/-- `isRegisteredSafeRangeBucket(name)`: if it returns `true`, the name is `key`. -/
abbrev backend.isRegisteredSafeRangeBucket.spec : Prop :=
  ∀ (name : GoSlice) (n : GoString) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ name ↦*{dq} n }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.isRegisteredSafeRangeBucket)) (Val #name))
  {{ (ok : Bool), RET #ok; name ↦*{dq} n ∗ ⌜ok = true → n = go!"key"⌝ }}

end spec

end EtcdGrove
end Perennial
