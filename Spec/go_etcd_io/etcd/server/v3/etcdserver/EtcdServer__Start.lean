/-
`(*EtcdServer).Start()` (`server.go`), translated with its body: `start`, then ten goroutines
through `GoAttach`. Lean-first (the request path's unit 4c, 2026-10-13); see `InvStart.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MonitorsOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyRecv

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

/-- **`s.Start()`** in both auth modes (the auth component's stage 2, 2026-11-04; until then `spec`
with auth off and `specOn` with auth on, now `specOff`/`specOn`, `ModeSpecs.lean`'s corollaries):
from `start.spec`'s premises (the construction premise at `.on γa` (no-mode N3 m5a: every server is built with the auth store), the lessor finding no
lease), the caller's thread token and two reader slots of `s.lgMu` (one for its `GoAttach`es, given
back; one for `monitorFileDescriptor`'s goroutine, which calls `Logger()`): `start`, then the read
loop (`LinearizableReadLoop`, verified) and nine names-only monitors (trust-boundary contracts)
attached; it returns the server's views in the mode (`isServerReqM`, `isServerReadM`), the store's
range check at a reader's lower bound (`srvAuthLb`, trivial with auth off), and the slots left for
request goroutines (`srvStartReaders`, the leader-change notifier's readers), and (R2c-4)
`start`'s right to stop the server (`srvStopRight`; a caller that never stops drops it).
(G2 keep mode, 2026-12-02) At either stop mode `K` (`run.spec`'s): the loop's share `rnWalTokLM K`, and
the stop right's requests `srvStopReqK (lent.isNone && K)`: `srvStopReq`, with the WAL stop's claim in keep mode at a
start that is not lent (#102 item 6, 2026-12-22: at a lent start the crash side keeps it); at `K = false`, the spec
before. (I-L) The caller selects the protocol link at the server's raft and late slot.
The same link stays in the apply invariant through startup and the run loop. (#99 boot4, 2026-12-19) With
`pool`, the caller hands the serving stocks in `srvMonitorsRun` and `Start` builds the gRPC run pool from them
and its read-loop slots (#102 item 6, C0, 2026-12-22: the running hash monitors no longer borrow from it, `srvMonTicket`); without, the checks are off and the
slots come back raw (`srvStartReaders`). (#102 item 6, 2026-12-22) It returns a receiver's share of
`s.readych` whose receive gives that the server applied the cluster's bootstrap log (`srvReadyBoot`), what a
stop request needs. -/
abbrev EtcdServer.Start.spec (lent : Option (SrvLent GF) := none)
    (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF := srvImgNone)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none) (pool : Bool := false) : Prop :=
  ∀ (K nv : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ receiptBound GF ≤ N + 1 ∧ ai₀ = W64 0⌝ ∗
      srvExpiryReady s E ρ ∗
      isServerBuiltCL lent (.on γa) s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLM K γn (srvRAddr s))
        (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) qo ∗ threadTok ∗
      srvLgReader s ∗ srvLgReader s ∗
      -- (D19i part 2) the storage version monitor's backend access (`NewServer`'s)
      srvSVRes s E ∗
      -- (audit B4a, D19m) the downgrade monitor off, (#99 boot2, 2026-12-19) the hash monitors off or
      -- running (`srvMonitorsRun`; until then off, `srvMonitorsOff`), and `monitorDowngrade`'s `lgMu`
      -- reader slot with (rdslot) `adjustTicks`'s transport slot and switch (`NewServer`'s
      -- `srvMonitorCfg`)
      srvMonitorsRun s E γr pool ∗ srvMonitorRes s ∗
      -- (2026-10-23) `publishV3`'s right to close `readych` (`NewServer`'s)
      srvReadyCloser s E }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
  {{ RET #(); ∃ γw : GName, isServerReqM γr.kv.au s E { ρ with wait := γw } ∗
      isServerReadM γr.kv.au s E γr ∗ (srvAuthLb s E ∗ srvReadyBoot s ρ) ∗
      srvGoRes s ∗ srvLgReader s ∗ srvStartReaders s E γr pool nv ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 1) (),
        ∃ n : Loc, srvLeaderChangedAddr s ↦□ n ∗ notifyReader n) ∗
      -- (#102 item 6, 2026-12-27) the caller chooses the kind of member (`nv`): one that never stops (it may then
      -- serve gRPC) gives up the stop right for its pools; one that may stop has it, and serves its peers and its
      -- health checks alone. Without the pools, the caller has the requests' tickets as well
      (if pool && nv then iprop(True) else ∃ (γg : GoNames) (dd : GoString),
        (if pool then iprop(True) else srvServeKit s E γg) ∗
        srvStopRightG s γg E ρ dd (srvStopImgL IL lent ρ γn dd)
          (srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop)) }}

end spec

end EtcdGrove
end Perennial
