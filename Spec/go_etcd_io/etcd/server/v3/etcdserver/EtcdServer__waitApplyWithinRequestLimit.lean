/-
`s.waitApplyWithinRequestLimit(timeout)` (`server.go`), with its body: added by etcd-io/etcd#22527
(publishV3's wait after a "too many requests" rejection; pr-nocrash, 2026-11-27).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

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

/-- **`s.waitApplyWithinRequestLimit(timeout)`**, any goroutine, with the read side's server facts:
it returns. (`ci := s.getCommittedIndex()`; at most `maxNormalGap`, return at once; else a `select`
over `s.applyWait.Wait(ci - maxNormalGap)`, a new timer's channel and `s.stopping`, with the timer
stopped by a `defer`.) It writes nothing the model sees. -/
abbrev EtcdServer.waitApplyWithinRequestLimit.spec : Prop :=
  ∀ (on : Bool) (s : Loc) (d : _root_.Perennial.time.Duration) (E : apply.AEnv GF) (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReadM on s E γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"waitApplyWithinRequestLimit")) (Val #d))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
