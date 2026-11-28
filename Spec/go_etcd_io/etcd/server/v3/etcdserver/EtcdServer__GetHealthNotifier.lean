/-
`(*EtcdServer).GetHealthNotifier` (`server.go`; pr-nocrash etcd#22675, the health notifiers' registry). Lean-first (no
Rocq counterpart); the vocabulary is `srvHealthReg` (`InvServe.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvHealthReg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.GetHealthNotifier()`** over the registry's invariant: nil (nothing registered yet) or a fresh
`*reloadingNotifier` (which re-reads the registry on every call). -/
abbrev EtcdServer.GetHealthNotifier.spec : Prop :=
  ∀ (s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvHealthReg s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"GetHealthNotifier")) (Val #()))
  {{ (n : GoInterface), RET #n; ⌜n = GoInterface.nil ∨
      ∃ p : Loc, n = interface.mkOk (go.GoType.PointerType reloadingNotifier.ty) #p⌝ }}

end spec

end EtcdGrove
end Perennial
