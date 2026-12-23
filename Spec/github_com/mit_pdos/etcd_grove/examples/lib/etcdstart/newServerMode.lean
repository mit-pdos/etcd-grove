/-
`newServerMode(name, peer, client, cluster, token, mode, retention, snapCount, catchUp, lg)`
(`examples/lib/etcdstart/common.go`; periodic mode, 2026-11-02): `newServer` with the auto-compactor's mode
a parameter -- member `name` of a new cluster with token `token` built, its configuration and
`etcdserver.NewServer`. Lean-first (no Rocq counterpart).

**The triple:** `newServer`'s (`Spec/.../common/newServer.lean`), in the compaction mode `cmp`, with the
auto-compactor's configuration by the compactor's slot (`v3compactor.bootCfg`, `NewServer`'s
premise: off in either mode, the retention zero; or on in compaction mode, in revision mode at a
positive retention of at least the cluster's, or in periodic mode at a period of at least 10ns and a
cluster retention of `0`); at `N` write tokens (`N + N` on until M2's item 15, stage B3), on with the boot bundle in
compaction mode (`memberBoot … true`).

**`specRestart`** (restart S7.4, 2026-11-14; `BuildServer.specRestart`'s, which it serves): the member
started again on the data directory its last stop left, at the retention `0`: the restart bundle
(`memberRestartRes`, the image), the cluster's persistent facts at the stopped names
(`memberRestartFacts`), `ETCD_VERIFY` off (restart3 A1, 2026-11-15: no restart-only rows, until then
`NewServer.specR`'s at every image's witnesses) and `bootstrap`'s restart contract (`bootPremiseR`) in place of a first start's boot bundle,
fresh directory and contract: an error, or the member built (`memberBuiltR`) at new names `ρ'` that
agree with the stopped ones where the cluster sees them (`restartNames`) and a new stand-in
environment, which the proof allocates (`memberRestartFacts_alloc`), with its data directory recorded.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Perennial.ProgramLogic.Bounds
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- See the file header. -/
abbrev newServerMode.spec : Prop :=
  ∀ (N : Nat) (name peerAddr client token mode : GoString)
    (retention snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
    (iu : GoString → List _root_.Perennial.net.url.URL) (Uok : BootURLs → Prop)
    (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (id : w64) (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF) (lm : lease.Mode),
  threadBound GF ≤ 2 ^ 28 → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  γ.vs = ps → γ.rule = srvRule (W64 0) bootLog → γ.boot = bootLog → bootLog.length ≤ 2 ^ 60 →
  γn.N = srvNet γ → γn.dir = dir → netDirOk dir → go!"http://" ++ peerAddr ∈ dir id →
  -- (2026-11-03, the final whole-`bootOk` review's M2) the directory names the peers
  rafthttp.bootCfg dir ps →
  Uok ⟨[httpURL peerAddr], [httpURL client], M, iu⟩ →
  -- (m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code") the member advertises
  -- exactly its entry of the initial cluster (`bootCfgRO`'s `config.advOk`: `advertiseMatchesCluster` compares them)
  ((M.lookup name).isSome → config.advOk [httpURL peerAddr] (iu name)) →
  -- (fmt stage 1, 2026-11-24) the addresses within etcd's URL bounds (`NewServer`'s `etcdURLsFit`)
  addrFits peerAddr → addrFits client →
  -- (2026-11-02, the backend-auth-split stage, Q8) the initial cluster's names valid UTF-8,
  -- `bootPremise`'s condition
  (∀ k, (M.lookup k).isSome → utf8Valid k) →
  -- (wal-fsfix, 2026-11-20, the user's decision) the member's name at most 200 bytes, so that its data
  -- directory fits (`bootCfgFresh`'s `Fs.DirFits`, from `dirFits_memberDataDir`)
  name.length ≤ 200 →
  -- the compactor's slot (`v3compactor.bootCfg`, `NewServer`'s premise; K1 of
  -- `notes/k8s-compactor-plan.md`): off in either compaction mode, or on in compaction mode
  v3compactor.bootCfg mode retention ρ.rd.kv.cret →
  apply.backendUnderQuota → storage.diskOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      -- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      -- (2026-11-02, the backend-auth-split stage) the thread's token, `NewServer`'s, given back
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      -- at `N` write tokens in both modes (M2's item 15, stage B3; until then `N + N` on, `N` more
      -- for the compaction's write-back stock)
      bootPremise N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      memberBoot γ ctxs ρ E₀ Φs id lm ∗
      netHttpOk γn id ∗
      -- (2026-11-03, the WAL's API, change 6; 2026-11-05, hub step 7, its start bundle) the
      -- member's WAL directory fresh: a first start
      memberFreshRes name {} γn }}
    (App (App (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServerMode))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token)) (Val #mode))
      (Val #retention)) (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err);
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ memberBuilt s ρ E₀ lg γn id N false (m := lm) ∗
          leaseTTLRowR s ps ∗
          -- (R2c-5) the data directory, the name's `.etcd`, with no dedicated WAL directory
          -- (`srvDataDir`, the slot's: `srvStop.dataDir`), which a stop request carries
          srvDataDir s (memberDataDir name) ∗
          -- (the `cmp` removal's Stage A) the configured retention (the slot's: `srvStop.retention`),
          -- which a stop request's scope takes at 0
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ retention) }}

/-- **`spec` with `bootstrap`'s contract borrowing a frame `R`** (2026-11-27, restartN's first boots): the
member's `bootPremiseF R` in place of `bootPremise`, `R` in the precondition and given back in the post, on every
path (`NewServer.specGAtA`'s frame). -/
abbrev newServerMode.specF : Prop :=
  ∀ (N : Nat) (name peerAddr client token mode : GoString)
    (retention snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
    (iu : GoString → List _root_.Perennial.net.url.URL) (Uok : BootURLs → Prop)
    (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (id : w64) (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF) (lm : lease.Mode)
    (R : IProp GF)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ReceiptBoundLe GF (N + 1)],
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  γ.vs = ps → γ.rule = srvRule (W64 0) bootLog → γ.boot = bootLog → bootLog.length ≤ 2 ^ 60 →
  γn.N = srvNet γ → γn.dir = dir → netDirOk dir → go!"http://" ++ peerAddr ∈ dir id →
  -- (2026-11-03, the final whole-`bootOk` review's M2) the directory names the peers
  rafthttp.bootCfg dir ps →
  Uok ⟨[httpURL peerAddr], [httpURL client], M, iu⟩ →
  -- (m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code") the member advertises
  -- exactly its entry of the initial cluster (`bootCfgRO`'s `config.advOk`: `advertiseMatchesCluster` compares them)
  ((M.lookup name).isSome → config.advOk [httpURL peerAddr] (iu name)) →
  -- (fmt stage 1, 2026-11-24) the addresses within etcd's URL bounds (`NewServer`'s `etcdURLsFit`)
  addrFits peerAddr → addrFits client →
  -- (2026-11-02, the backend-auth-split stage, Q8) the initial cluster's names valid UTF-8,
  -- `bootPremise`'s condition
  (∀ k, (M.lookup k).isSome → utf8Valid k) →
  -- (wal-fsfix, 2026-11-20, the user's decision) the member's name at most 200 bytes, so that its data
  -- directory fits (`bootCfgFresh`'s `Fs.DirFits`, from `dirFits_memberDataDir`)
  name.length ≤ 200 →
  -- the compactor's slot (`v3compactor.bootCfg`, `NewServer`'s premise; K1 of
  -- `notes/k8s-compactor-plan.md`): off in either compaction mode, or on in compaction mode
  v3compactor.bootCfg mode retention ρ.rd.kv.cret →
  apply.backendUnderQuota → storage.diskOk →
  {{ R ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      -- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      -- (2026-11-02, the backend-auth-split stage) the thread's token, `NewServer`'s, given back
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      -- at `N` write tokens in both modes (M2's item 15, stage B3; until then `N + N` on, `N` more
      -- for the compaction's write-back stock)
      bootPremiseF R N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      memberBoot γ ctxs ρ E₀ Φs id lm ∗
      netHttpOk γn id ∗
      -- (2026-11-03, the WAL's API, change 6; 2026-11-05, hub step 7, its start bundle) the
      -- member's WAL directory fresh: a first start
      memberFreshRes name {} γn }}
    (App (App (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServerMode))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token)) (Val #mode))
      (Val #retention)) (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); R ∗ (
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ memberBuilt s ρ E₀ lg γn id N false (m := lm) ∗
          leaseTTLRowR s ps ∗
          -- (R2c-5) the data directory, the name's `.etcd`, with no dedicated WAL directory
          -- (`srvDataDir`, the slot's: `srvStop.dataDir`), which a stop request carries
          srvDataDir s (memberDataDir name) ∗
          -- (the `cmp` removal's Stage A) the configured retention (the slot's: `srvStop.retention`),
          -- which a stop request's scope takes at 0
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ retention)) }}

/-- **`specAt`** (F7 step 2): `spec` with the member's lessor at the caller's name `γl` (`NewServer.specGAt`'s): half
of `γl`'s ghost map authority at `∅` and its slot in the pre, the member built with its lessor at `γl`
(`memberBuiltL`) in the post. -/
abbrev newServerMode.specAt : Prop :=
  ∀ (N : Nat) (name peerAddr client token mode : GoString)
    (retention snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
    (iu : GoString → List _root_.Perennial.net.url.URL) (Uok : BootURLs → Prop)
    (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (id : w64) (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF) (lm : lease.Mode) (γl : GName),
  threadBound GF ≤ 2 ^ 28 → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  N + 7 + bootWB ≤ backend.wbInit →
  γ.vs = ps → γ.rule = srvRule (W64 0) bootLog → γ.boot = bootLog → bootLog.length ≤ 2 ^ 60 →
  γn.N = srvNet γ → γn.dir = dir → netDirOk dir → go!"http://" ++ peerAddr ∈ dir id →
  rafthttp.bootCfg dir ps →
  Uok ⟨[httpURL peerAddr], [httpURL client], M, iu⟩ →
  -- (m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code") the member advertises
  -- exactly its entry of the initial cluster (`bootCfgRO`'s `config.advOk`: `advertiseMatchesCluster` compares them)
  ((M.lookup name).isSome → config.advOk [httpURL peerAddr] (iu name)) →
  addrFits peerAddr → addrFits client →
  (∀ k, (M.lookup k).isSome → utf8Valid k) →
  name.length ≤ 200 →
  v3compactor.bootCfg mode retention ρ.rd.kv.cret →
  apply.backendUnderQuota → storage.diskOk →
  {{ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      bootPremise N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      memberBoot γ ctxs ρ E₀ Φs id lm ∗
      netHttpOk γn id ∗
      memberFreshRes name {} γn }}
    (App (App (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServerMode))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token)) (Val #mode))
      (Val #retention)) (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err);
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ memberBuiltL s ρ E₀ lg γn id N false lm γl ∗
          leaseTTLRowR s ps ∗
          srvDataDir s (memberDataDir name) ∗
          -- (the `cmp` removal's Stage A) the configured retention (the slot's: `srvStop.retention`),
          -- which a stop request's scope takes at 0
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ retention) }}


/-- See the file header (`specRestart`). -/
abbrev newServerMode.specRestart : Prop :=
  ∀ (N : Nat) (name peerAddr client token mode : GoString)
    (retention snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
    (iu : GoString → List _root_.Perennial.net.url.URL) (Uok : BootURLs → Prop)
    (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (id : w64) (γ : SrvRaft) (ρ : ReqNames) (γn : NetNames GF)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ReceiptBoundLe GF (N + 1)],
  N + 7 + bootWB ≤ backend.wbInit →
  γ.vs = ps → γ.rule = srvRule (W64 0) bootLog → γ.boot = bootLog → bootLog.length ≤ 2 ^ 60 →
  γn.N = srvNet γ → γn.dir = dir → netDirOk dir → go!"http://" ++ peerAddr ∈ dir id →
  rafthttp.bootCfg dir ps →
  Uok ⟨[httpURL peerAddr], [httpURL client], M, iu⟩ →
  -- (m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code") the member advertises
  -- exactly its entry of the initial cluster (`bootCfgRO`'s `config.advOk`: `advertiseMatchesCluster` compares them)
  ((M.lookup name).isSome → config.advOk [httpURL peerAddr] (iu name)) →
  -- (fmt stage 1, 2026-11-24) the addresses within etcd's URL bounds (`NewServer`'s `etcdURLsFit`)
  addrFits peerAddr → addrFits client →
  -- (landing B1, 2026-12-23) the member's name within `NewServer`'s bound, as at a first start
  name.length ≤ 200 →
  -- the auto-compactor off (a restart is in the stop's scope: no compaction mode)
  retention = W64 0 →
  apply.backendUnderQuota → storage.diskOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      bootPremiseR N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      memberRestartRes name {} γn γ ρ id ∗ netHttpOk γn id ∗
      memberRestartFacts γ ρ id ∗ ⌜EtcdVerifyOff (GF := GF)⌝ }}
    (App (App (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServerMode))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token)) (Val #mode))
      (Val #retention)) (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err);
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ ∃ (ρ' : ReqNames) (E₀' : apply.AEnv GF),
          ⌜restartNames ρ ρ'⌝ ∗ memberBuiltR s ρ' E₀' lg γn id N false ∗
          srvDataDir s (memberDataDir name) ∗
          -- (the `cmp` removal's Stage A) the configured retention (the slot's: `srvStop.retention`),
          -- which a stop request's scope takes at 0
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ retention) }}

end spec

end etcdstart
end EtcdGrove
end Perennial
