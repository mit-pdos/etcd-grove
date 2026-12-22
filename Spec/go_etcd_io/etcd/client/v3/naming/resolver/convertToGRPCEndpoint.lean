/-
**`convertToGRPCEndpoint(ups)`** (`resolver.go`; #102 item 7, 2026-12-22): one endpoint per registration of the map,
with its address, in some order.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

/-- See the file header. -/
abbrev convertToGRPCEndpoint.spec : Prop :=
  ∀ (mr : Loc) (mm : GMap GoString Loc) (us : List EpUp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.resolver ∗ mr ↦$ mm ∗ upEntries mm (upMap us) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.naming.resolver.convertToGRPCEndpoint)) (Val #mr))
  {{ (sl : GoSlice), RET #sl; mr ↦$ mm ∗ ∃ addrs : List GoString, ⌜epAddrs us addrs⌝ ∗ grpcEpsAt sl addrs }}

end spec

end naming
end EtcdGrove
end Perennial
