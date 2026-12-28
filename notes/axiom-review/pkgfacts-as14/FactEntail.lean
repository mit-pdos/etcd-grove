module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot

/-! `net`'s and `types`' new imports (notes/axiom-review/pkgfacts-as14.md): which facts were already held. -/
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

section

/-- `net` already imported `os`, whose fact holds `internal/bytealg`'s: `net`'s new import adds nothing. -/
theorem os_bytealg : isPkgInit (PROP := IProp GF) pkg_id.os ⊢ isPkgInit (PROP := IProp GF) pkg_id.internal.bytealg := by
  iintro #H; iPkgInit
end
section

/-- `types` already imported `fmt`, whose fact holds `errors`'. -/
theorem fmt_errors : isPkgInit (PROP := IProp GF) pkg_id.fmt ⊢ isPkgInit (PROP := IProp GF) pkg_id.errors := by
  iintro #H; iPkgInit
end
section
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
abbrev srvInit14 : IProp GF := isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver
/-- the server's fact holds `net`'s ... -/
theorem srv_net : srvInit14 (GF := GF) ⊢ isPkgInit (PROP := IProp GF) pkg_id.net := by
  iintro #H; iPkgInit
/-- ... and `types`' -/
theorem srv_types : srvInit14 (GF := GF) ⊢
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types := by
  iintro #H; iPkgInit
end
#print axioms os_bytealg
#print axioms fmt_errors
#print axioms srv_net
#print axioms srv_types
end Perennial.EtcdGrove
end
