/-
Spec of `(s *EtcdServer) Attach(ctx) (context.Context, func(), error)` (package `go.etcd.io/etcd/server/v3/etcdserver`,
`drain.go`): an HTTP handler whose request reads the store makes the server's stop wait for it. Lean-first (no Rocq
counterpart; #102 item 6, 2026-12-27).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write
public import Perennial.Proof.context.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The server's own context** (persistent): `s.ctx` is a context, done once the server is stopping (`start`). -/
def srvCtxBuilt (s : Loc) : IProp GF :=
  iprop(∃ (c : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF)),
    srvCtxAddr s ↦□ GoInterface.ok c ∗ _root_.Perennial.context.isContext c cd)

instance srvCtxBuilt_persistent (s : Loc) : Persistent (srvCtxBuilt (GF := GF) s) := by
  unfold srvCtxBuilt; infer_instance

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Attach(ctx)`**, any goroutine, with a reader slot of `wgMu` and its level-5 token, at any context. On success
the caller is attached (`goAttached`: the server's stop waits for it, and it can borrow a request reader,
`goLoan_takeK`) and gets a child of `ctx`, with `ctx`'s values and deadline, which the server's stop cancels, so that the
stop does not wait for a request that waits; and `detach`, which takes the receipt back and returns the level-5 token.
Otherwise the error is `errors.ErrStopped` and the server is stopping (`goStopped`), which does not happen on one whose
stop right was given up (`goStopped_never`). -/
abbrev EtcdServer.Attach.spec : Prop :=
  ∀ (s : Loc) (γ : GoNames) (ctx : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvWgReaderAt s γ ∗ srvCtxBuilt s ∗ levelTok 5 ∗ _root_.Perennial.context.isContext ctx cd }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Attach")) (Val #(interface.ok ctx)))
  {{ (ctx' : GoInterface) (detach : GoFunc) (err : GoInterface), RET (PairV (PairV #ctx' #detach) #err);
      srvWgReaderAt s γ ∗
      ((⌜err = GoInterface.nil⌝ ∗ goAttached γ ∗
          (∃ (c : GoInterfaceOk) (γ' : _root_.Perennial.context.ContextNames), ⌜ctx' = GoInterface.ok c⌝ ∗
            _root_.Perennial.context.isContext c { cd with PDone := iprop(True), Done_gn := γ' } ∗
            _root_.Perennial.context.ctxValueFrom ctx c) ∗
          □ (∀ Φ : val → IProp GF, goAttached γ -∗ ▷ (levelTok 5 -∗ Φ #()) -∗
            WP (App (Val #detach) (Val #())) {{ Φ }})) ∨
        (txn.errVarIs errors.ErrStopped err ∗ goStopped γ ∗ levelTok 5)) }}

end spec

end EtcdGrove
end Perennial
