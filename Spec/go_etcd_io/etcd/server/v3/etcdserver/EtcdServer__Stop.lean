/-
`s.Stop()` (`server.go:1395-1401`): the graceful stop, `TryTransferLeadershipOnShutdown` (an error only
logged), then `HardStop`. Lean-first (no Rocq counterpart); #102 item 6 (2026-12-22).

**Stated as `HardStop.specG`** (`InvRestart.lean`), at any escrow `Img` and any stop request `SR`: `Stop`
adds to `HardStop` a transfer that the stop does not depend on, so it sends the same request and takes
the same image, and what the request carries is the caller's and `run`'s matter, not `Stop`'s. The
stopped member's image is the instance `Img := srvDiskImage γ ρ id dd`, `SR := srvStopReq s E ρ dd`
(`srvStopRight_eq_G`), as for `HardStop.spec`.

**The transfer's premises** are `TryTransferLeadershipOnShutdown`'s: the server's request and read sides,
which `Start` gives, and two reader slots, given back. The request side is at names `ρq` of its own:
`Start` gives it at `{ ρ with wait := w }` and the stop right at `ρ`.

**Who supplies the slots.** `srvLgReader s`: `Start` returns one. `srvTrReader s`: `Start` returns none by
itself (`NewServer` puts one in `srvMonitorRes`, which `Start` gives to `adjustTicks`'s goroutine for good, and
the others in `leadTimeMu`'s pairs, `srvLeadTimeReader`). The caller borrows one of those pairs from the
revocation's built part with level 2 of its thread token and a later credit (`srvRevokeBuilt_innerBorrow`), and
gives it back after the call (`srvRevokeInnerLoan_giveBack`), which is why the post returns the slot.
`srvRevokeBuilt` is persistent, and a started member's owner has it either way: with `Start`'s `pool` in its post
(`srvStartReaders`), without in the serving stocks it kept (`srvServeStock`), to be taken out before
`srvStopReaders_intro` consumes them (as `memberUp_splitStop` does). No caller does this yet: the examples stop
with `HardStop`.

**What it does not say**: that leadership moved, or that this member was not the leader when it stopped
(Go logs a failed transfer and stops anyway).

-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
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

/-- See the file header. -/
abbrev EtcdServer.Stop.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρq : ReqNames) (γr : ReadNames) (dd : GoString) (Img SR : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρq.kv.au s E ρq ∗ isServerReadM ρq.kv.au s E γr ∗ srvLgReader s ∗ srvTrReader s ∗
      srvStopRightG s E ρ dd Img SR ∗ SR }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Stop")) (Val #()))
  {{ RET #(); srvLgReader s ∗ srvTrReader s ∗ Img }}

end spec

end EtcdGrove
end Perennial
