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

**Who supplies the slots.** The logger's (`srvLgReader`) is `Start`'s. The transport's (`srvTrReader`) `Start`
does not name: the caller borrows it from the member's inner pool, inside a `srvLeadTimeReader`, with level 2 of
its thread token and a later credit (`srvRevokeBuilt_innerBorrow`), and gives it back after the call
(`srvRevokeInnerLoan_giveBack`): `spec_built` does both. `srvRevokeBuilt` is persistent, in `Start`'s post with
`pool` (`srvStartReaders`), else in the serving stocks the caller kept (`srvServeStock`; taken out before
`srvStopReaders_intro` consumes them, as `memberUp_splitStop` does). The loan is out during `HardStop`: if `run` is
ever made to reclaim that pool before it closes `done`, the slot must come from elsewhere or go back first.

**Its scope.** One `Stop` per server: the stop right is consumed, so a second or concurrent `Stop` has no spec (Go
allows it, and etcd's embed test does it). At the request `Start` fixes (`srvStopReq`, `srvStopReqK`), auth off and
the store's serving readers handed back, so not a member whose readers are in the run pool (`Start`'s `pool`).

**What it does not say**: that leadership moved, or that this member was not the leader when it stopped
(Go logs a failed transfer and stops anyway).

-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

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

/-- **`Stop` with the transport's slot borrowed from the revocation's built part**, by level 2 of the caller's
thread token (given back) and a later credit: `spec` between a borrow and a give-back. -/
theorem EtcdServer.Stop.spec_built (h : EtcdServer.Stop.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ ρq : ReqNames) (γr : ReadNames) (dd : GoString) (Img SR : IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρq.kv.au s E ρq ∗ isServerReadM ρq.kv.au s E γr ∗ srvLgReader s ∗
      srvRevokeBuilt s E ∗ £ 1 ∗ levelTok 2 ∗ srvStopRightG s E ρ dd Img SR ∗ SR }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Stop")) (Val #()))
  {{ RET #(); srvLgReader s ∗ levelTok 2 ∗ Img }} := by
  iintro %Φ ⟨Hp, Hreq, Hrd, Hlr, Hb, Hlc, H2, Hright, Hsr⟩ HΦ
  iapply fupd_wp
  imod srvRevokeBuilt_innerBorrow s E ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc Hb H2] with ⟨⟨Hlt, HRD⟩, Hl⟩
  · iframe Hlc Hb H2
  iunfold srvLeadTimeReader at Hlt
  icases Hlt with ⟨Hm, Htr⟩
  imodintro
  iapply wp_fupd
  iapply (h s E ρ ρq γr dd Img SR) $$ [Hp Hreq Hrd Hlr Htr Hright Hsr]
  · iframe Hp Hreq Hrd Hlr Htr Hright Hsr
  iintro !> ⟨Hlr, Htr, Himg⟩
  imod srvRevokeInnerLoan_giveBack s E ⊤ (fun _ _ => CoPset.mem_full) $$ [Hl Hm Htr HRD] with H2
  · iunfold srvLeadTimeReader; iframe Hl Hm Htr HRD
  imodintro
  iapply HΦ
  iframe Hlr H2 Himg

end spec

end EtcdGrove
end Perennial
