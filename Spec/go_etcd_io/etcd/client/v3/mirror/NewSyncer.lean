/-
`mirror.NewSyncer(c, prefix, rev)` (`client/v3/mirror/syncer.go`). Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.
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

/-- **`NewSyncer(c, prefix, rev)`**: a `Syncer`, a `*syncer` of the client `c` and the prefix, whose revision the caller
owns (`0`: `SyncBase` chooses). -/
abbrev NewSyncer.spec : Prop :=
  ∀ (cl : Loc) (p : GoString) (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.mirror }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.mirror.NewSyncer)) (Val #cl)) (Val #p)) (Val #rev))
  {{ (s : Loc), RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.mirror.syncer.ty) #s : GoInterface);
      isSyncer (GF := GF) s cl p ∗ syncerRev s ↦ rev }}

end spec

end EtcdGrove
end Perennial
