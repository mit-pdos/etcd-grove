/-
`etcdmain`'s `init.«1»`: it adds `newGRPCProxyCommand`'s command to `rootCmd`, which keeps its own flags and has no parent.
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
abbrev etcdmain.init_1.spec : Prop :=
  ∀ (root : Loc) (names : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ etcdmain.proxyVars (GF := GF) ∗ globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.rootCmd ↦ root ∗
      cobra.ownCommand root names null }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.init.«1»)) (Val #()))
  {{ RET #(); globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.rootCmd ↦ root ∗ cobra.ownCommand root names null }}

end spec

end EtcdGrove
end Perennial
