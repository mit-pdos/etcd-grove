/-
`(*config.ServerConfig).hasLocalMember()` and `VerifyBootstrap()` on a configuration with no initial cluster (a nil map: what
`embed.StartEtcd` passes for an initialized member, `p2-su-mlaw`, 2026-12-24): an error, "couldn't find local name". Variants of
`ServerConfig__hasLocalMember.lean`'s and `ServerConfig__VerifyBootstrap.lean`'s, which take a map that is there.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.config
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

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

/-- **`c.hasLocalMember()` with a nil initial cluster**: an error `Er` holds of. -/
abbrev config.ServerConfig.hasLocalMember.specNoMapErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), cfg.InitialPeerURLsMap' = null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"hasLocalMember")) (Val #()))
  {{ (err : GoInterface), RET #err; Er err }}

/-- **`c.VerifyBootstrap()` with a nil initial cluster**: an error `Er` holds of. -/
abbrev config.ServerConfig.VerifyBootstrap.specNoMapErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), cfg.InitialPeerURLsMap' = null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"VerifyBootstrap")) (Val #()))
  {{ (err : GoInterface), RET #err; Er err }}

end spec

end EtcdGrove
end Perennial
