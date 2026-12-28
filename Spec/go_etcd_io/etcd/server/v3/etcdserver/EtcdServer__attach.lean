/-
Spec of `(s *EtcdServer) attach() bool` (package `go.etcd.io/etcd/server/v3/etcdserver`, `drain.go`): a request
handler makes the server's stop wait for it. Lean-first (no Rocq counterpart; #102 item 6, 2026-12-27).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- **`s.attach()`**, any goroutine, with a reader slot of `wgMu` and its level token: level 5 for a handler (`h = true`), level 1 for `GoAttach`, which
starts a goroutine in the caller's place (`h = false`, `goAttach_fork`). `true`: the caller is attached
(`goAttached`): the server's stop waits for its `s.wg.Done()` (`wp_goAttached_Done`, which gives the token back) before
it closes the store and the backend, so with this receipt it borrows a request reader (`goLoan_takeK`). `false`: the
server is stopping (`goStopped`), which does not happen on one whose stop right was given up (`goStopped_never`). -/
abbrev EtcdServer.attach.spec : Prop :=
  ∀ (s : Loc) (γ : GoNames) (h : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvWgReaderAt s γ ∗
      levelTok (goEntryLevel h) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"attach")) (Val #()))
  {{ (b : Bool), RET #b; srvWgReaderAt s γ ∗
      if b then goEntry γ h else iprop(goStopped γ ∗ levelTok (goEntryLevel h)) }}

end spec

end EtcdGrove
end Perennial
