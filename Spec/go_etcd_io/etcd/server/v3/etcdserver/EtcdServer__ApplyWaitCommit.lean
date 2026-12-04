/-
`s.ApplyWaitCommit()` (`server.go:634`): `s.applyWait.Wait(s.getCommittedIndex())`. Lean-first (no Rocq
counterpart); #85 (2026-12-04), the `waitch` etcd's `LeaseHandler` gives the peer lease handler
(`leasehttp.NewHandler(s.lessor, s.ApplyWaitCommit)`, `server.go:648`). `SpecPlan`'s statement
(`SpecPlan/Spec/.../EtcdServer__ApplyWaitCommit.lean`) in this tree's vocabulary: a channel that
closes once the server has applied an index at least the committed one it read.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-- **`s.ApplyWaitCommit()`**, any goroutine, with the read side's server facts (persistent): a
committed index `d` it read (`committedAtLeast γr d`), and the channel of the apply-wait registry
for `d`, a broadcast channel whose close gives `appliedAtLeast γr d`. -/
abbrev EtcdServer.ApplyWaitCommit.spec : Prop :=
  ∀ (s : Loc) (on : Bool) (E : apply.AEnv GF) (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReadM on s E γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ApplyWaitCommit")) (Val #()))
  {{ (ch : Loc), RET #ch; ∃ (d : w64) (Q : IProp GF), committedAtLeast γr d ∗
      waitBcast ch Q ∗ □ (Q -∗ appliedAtLeast γr d) }}

end spec

end EtcdGrove
end Perennial
