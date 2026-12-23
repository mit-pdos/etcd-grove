/-
`(*mirror.syncer).SyncUpdates(ctx)` (`client/v3/mirror/syncer.go`). Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.mirror.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client mirror

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.mirror.Assumptions]

/-- **`s.SyncUpdates(ctx)`** is the client's watch of the prefix from the revision after the syncer's: it calls the
`Watch` of the client's `Watcher` `w` with `WithPrefix()` and `WithRev(R+1)`, and returns its channel. The contract of
`w`'s `Watch` at that request is the caller's (`watcher.Watch.spec`, or `Watch_dist.spec` across machines). The
syncer's revision is not `0` (the code panics: call it after `SyncBase`). -/
abbrev syncer.SyncUpdates.spec : Prop :=
  ∀ (s cl : Loc) (p : GoString) (R : w64) (dq : DFrac) (ctx w : GoInterfaceOk) (Post : Loc → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.mirror ∗ isSyncer (GF := GF) s cl p ∗
      syncerRev s ↦{dq} R ∗ ⌜R ≠ W64 0⌝ ∗ clientF cl go!"Watcher" ↦□ GoInterface.ok w ∗
      (∀ opts_sl : GoSlice,
        {{ optsAt opts_sl [withPrefixM, withRevM (R + W64 1)] }}
          (App (App (App (Val #(methods w.ty go!"Watch" w.v)) (Val #(GoInterface.ok ctx))) (Val #p)) (Val #opts_sl))
        {{ (ch : Loc), RET #ch; Post ch }}) }}
    (App (Val (s @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.mirror.syncer.ty @!! go!"SyncUpdates"))
      (Val #(GoInterface.ok ctx)))
  {{ (ch : Loc), RET #ch; syncerRev s ↦{dq} R ∗ Post ch }}

end spec

end EtcdGrove
end Perennial
