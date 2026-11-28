/-
`s.LinearizableReadNotify(ctx)` (`interface.go`... `server.go`): `s.read.LinearizableReadNotify(ctx)`, over the read loop's contract (`isReadNotify`).
Lean-first (no Rocq counterpart); the request path's unit 3b (2026-10-12).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.LinearizableReadNotify(ctx)`, a one-line delegation to the read loop's (`isReadNotify`, met by
`read.NewRead`'s result, the request path's unit 4a): `nil` only once the applied index reached
the committed index `c` the caller knew of (`readIndexOk`), else an error the gRPC layer can take, one of `readErrIs`'s (k8s etcd3 7c-2 part 2, S3b);
the caller's reader slot of the read loop's lock (`readReader`) is given back. -/
abbrev EtcdServer.LinearizableReadNotify.spec : Prop :=
  ∀ (s r : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (c : w64) (g : GName) (Q : List EntryModel → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvReadAddr s ↦□ r ∗ isReadNotify r γr (srvLgReader s) ∗ mvcc.txnCtx ctx cd ∗
      context.reqIdOk ctx ∗ committedAtLeast γr c ∗
      readReader r γr ∗ srvLgReader s ∗ savedPredOwn g DFrac.discard Q ∗ kvDep γr.kv Q }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LinearizableReadNotify"))
      (Val #(GoInterface.ok ctx)))
  {{ (err : GoInterface), RET #err; readReader r γr ∗ srvLgReader s ∗ applyErrIs err ∗ readErrIs err ∗
      (⌜err = GoInterface.nil⌝ -∗ readIndexOk γr c ∗ readServed γr c g) }}

end spec

end EtcdGrove
end Perennial
