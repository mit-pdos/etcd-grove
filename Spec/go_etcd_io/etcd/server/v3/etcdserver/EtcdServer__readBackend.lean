/-
`s.readBackend(read)` (`server.go`, the fork's `dd036f082`): `read()` under `s.bemu`'s read lock, or
`ErrStopped` without running it once `Cleanup` set `s.beClosed`. Lean-first (no Rocq counterpart);
readclose, 2026-12-09 (#84 7556515091).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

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

/-- **`s.readBackend(read)`**, any goroutine, with a reader slot of `s.bemu` (given back), `P`, and
the closure's triple `{P} read() {Q}`: `nil` and `Q` (the backend was open, `read` ran under the read
lock), or `ErrStopped`'s value and `P` back (`Cleanup` had closed the backend: `read` did not run). -/
abbrev EtcdServer.readBackend.spec : Prop :=
  ∀ (s : Loc) (read : GoFunc) (P Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvBemuReader s ∗ P ∗ {{ P }} (App (Val #read) (Val #())) {{ RET #(); Q }} }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"readBackend")) (Val #read))
  {{ (err : GoInterface), RET #err; srvBemuReader s ∗
      ((⌜err = GoInterface.nil⌝ ∗ Q) ∨
        (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped ↦□ err ∗ P)) }}

end spec

end EtcdGrove
end Perennial
