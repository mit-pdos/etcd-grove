/-
`etcd grpc-proxy start`'s command: a new command without a parent, with its 39 flags, whose defaults are in their variables.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.FlagVars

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
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [cobra_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

/-- See the file header. -/
abbrev etcdmain.newGRPCProxyStartCommand.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ etcdmain.proxyVars (GF := GF) }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.newGRPCProxyStartCommand)) (Val #()))
  {{ (c : Loc) (names : List GoString), RET #c; cobra.ownCommand c names null }}

end spec

end EtcdGrove
end Perennial
