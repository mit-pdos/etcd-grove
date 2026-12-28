/-
`(*EtcdServer).start()` (`server.go`), translated with its body: it sets the fields the server's
goroutines share and starts `run`. Lean-first (the request path's unit 4c, 2026-10-13); see
`InvStart.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL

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

/-- **`s.start()`** in both auth modes (the auth component's stage 2, 2026-11-04; until then `spec`
with auth off and `specOn` with auth on, now `specOff`/`specOn`, `ModeSpecs.lean`'s corollaries):
from the construction premise in the component `C` (`isServerBuiltC`; until auth-lease S3c,
2026-11-15, also the lessor finding no lease, `acLessor C`), in the environment's mode, it sets the snapshot defaults, the wait registries
(`w`, `applyWait`), the channels `done`, `stop`, `stopping`, the server's context, the read loop's
`*Read` and the leader-change notifier, sets up `GoAttach`'s protocol, and starts `run`
(`isServerRunC C`, with the write budget `srvWTPool E` made of the `N` write tokens, D19b: under
the pure premise `receiptBound GF ≤ N + 1`); it returns the server's persistent views in the
mode (`isServerReqM`, at the wait's fresh names, and `isServerReadM`), the store's range check at a
reader's lower bound (`srvAuthLb`, trivial with auth off), and what `Start`'s goroutines and the
request path's get (`srvStarted`, at the mode's model state), and (H2, 2026-11-05) the write
budget with its register set to `GoAttach`'s receipts' name `γg.run` and (#102 item 11 stage 2, 2026-12-22) the
storage version monitor's half of its session's state (`srvWTMon`), with `Start`'s reader slot of
`wgMu` at `γg` (so that the storage-version monitor `Start` attaches runs with a receipt at the
registered name), and (R2c-4) the right to stop the server (`srvStopRight`, at its raft names
`ρ.rd.raft.raft`, its member id and the configuration's data directory): `start` makes `stop`,
on which `run` receives the stop requests, and `done`, whose close announces the stopped server's
image escrowed for the right's claim (until then `run` never stopped). The apply
thread's ghost log from index `0` (`ai₀ = 0`; each applied entry takes a write token, which bounds
the applied index, `srvWTPool_bound`); (restart S4, 2026-11-12) Go's from the start log `P` the
construction premise carries (`srvBuiltRestartR`: `P = []` at a first start, the WAL snapshot's
prefix of the backend's log at a restart).
(G2 keep mode, 2026-12-02) At either stop mode `K` (`run.spec`'s): the loop's share `rnWalTokLM K`, and
the stop right's requests `srvStopReqK (lent.isNone && K)`: `srvStopReq`, with the WAL stop's claim in keep mode at a
start that is not lent (#102 item 6, 2026-12-22: at a lent start the crash side keeps it); at `K = false`, the spec
before. (I-L) The caller selects the protocol link at the server's raft and late slot.
The same link stays in the apply invariant through startup and the run loop. -/
abbrev EtcdServer.start.spec (lent : Option (SrvLent GF) := none)
    (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF := srvImgNone)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 start at the families") `run.spec`'s families: the server's CI and hook predicates, the
    -- batch lock's family per generation and the starting generation; the built row's persistent meta-snapshot bundle
    -- `MSt` (`start.wp_proofLink`'s `hMS` reads `run`'s meta-snapshot rows and seed off it); the applier's channel and
    -- backend row. Defaults as before.
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    (MSt : Cluster → ApplyNames → RNNames GF → IProp GF := fun cl γ _ => srvMetaSnap cl γ)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  ∀ (K : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ receiptBound GF ≤ N + 1 ∧ ai₀ = W64 0⌝ ∗
      srvExpiryReady s E ρ ∗
      isServerBuiltCL lent (.on γa) s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLM K γn (srvRAddr s))
        (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) qo (TMt γr.raft.raft.cl tag0) HkSp (CIPc γr.raft.raft.cl)
        (MSt γr.raft.raft.cl γ γn) Chan be (TMht γr.raft.raft.cl tag0) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"start")) (Val #()))
  {{ RET #(); ∃ γw : GName, isServerReqM γr.kv.au s E { ρ with wait := γw } ∗
      isServerReadM γr.kv.au s E γr ∗ srvAuthLb s E ∗
      srvStarted s γr ρ Er.RQ (kvStM γr.kv.au γr.kv) ∗
      ∃ (γp : WTNames) (γg : GoNames), srvWTPool E γp ∗
        dghostVar γp.reg DFrac.discard (some γg.run) ∗ srvWTMon γp ∗ srvWgReaderAt s γg ∗
        -- (#102 item 6, C0, 2026-12-22) the two hash monitors' store readers
        srvMonTicket E γg ∗ srvMonTicket E γg ∗
        -- (#102 item 6, 2026-12-27) the requests' readers, `run`'s to collect, and their slots of `wgMu`
        srvServeTickets s E γg ∗
        ∃ dd : GoString, srvStopRightG s γg E ρ dd (srvStopImgL IL lent ρ γn dd)
          (srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop) }}

end spec

end EtcdGrove
end Perennial
