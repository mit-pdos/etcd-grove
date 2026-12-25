/-
`(*embed.Etcd).Close` (`server/embed/etcd.go:413`), in its early form: what `StartEtcd`'s deferred function runs when no server was made. (p2-su-close, 2026-12-25)
Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Etcd__Close.lean`. Lean-first. What `Close` needs on a serving member: `notes/real-startup-plan.md`, "`Close` on a
serving member".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts
public import Proof.go_etcd_io.etcd.server.v3.verify.Env

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net
open go_etcd_io.etcd.server.v3.embed (Etcd)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **The early `e.Close()`**: of an `Etcd` with no server and no error channel, whose serving contexts are closed (`embed.ownEtcdEarly`), whichever of its listeners
opened: it closes them and returns. It needs `ETCD_VERIFY` unset: `Close` ends with `verify.MustVerifyIfEnabled` on the data directory, which with `storage_wal` or
`all` exits or panics if the directory fails the check, and `NewServer` may have failed because of what is in it. -/
abbrev embed.Etcd.Close.specEarly (Lp : GoInterface → IProp GF) : Prop :=
  ∀ (e : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (us : embed.CfgURLs) (u : _root_.Perennial.net.url.URL),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ ⌜etcdVerifyUnset (hG := hG)⌝ ∗ embed.ownEtcdEarly Lp embed.isClosedCtx e c us u }}
    (App (Val (e @!! go.GoType.PointerType Etcd.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
