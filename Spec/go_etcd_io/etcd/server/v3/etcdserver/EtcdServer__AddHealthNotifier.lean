/-
`(*EtcdServer).AddHealthNotifier` (`server.go`; pr-nocrash etcd#22675, the health notifiers' registry). Lean-first (no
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

/-- **`s.AddHealthNotifier(n)`** of a nil notifier or one of pointer type (`v3rpc.Server`'s listener
notifier), over the registry's invariant: it returns (appending `n` to the registered slice, by a
`CompareAndSwap` loop). -/
abbrev EtcdServer.AddHealthNotifier.spec : Prop :=
  ∀ (s : Loc) (n : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvHealthReg s ∗
      ⌜n = GoInterface.nil ∨ ∃ (t : go.GoType) (p : Loc), n = interface.mkOk (go.GoType.PointerType t) #p⌝ }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"AddHealthNotifier")) (Val #n))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
