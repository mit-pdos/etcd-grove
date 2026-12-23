/-
`BuildServer(name, peer, client, cluster, token, snapCount, catchUp, lg)`
(`examples/lib/etcdstart/common.go`; 2026-11-02, the restart plan's R2a): member `name` of a new cluster
with token `token` built, serving nothing -- `newServer` with the auto-compactor off -- for an
example that keeps its listeners (`examples/etcd/restart`). Lean-first (no Rocq counterpart).

**The triple:** `newServer.spec`'s at retention `0` (a first start: `bootstrap`'s contract describes
a new cluster's first start), at any snapshot settings.

With the server's data directory recorded (`srvDataDir`, the name's `.etcd`: R2c-5, until then
a second spec's, `specStop`, a draft hypothesis); what `NewServer` kept for the stop is in the
built member (`memberBuilt`'s `srvStop.keep`), from which `Start` gives the right to stop it.

**`specRestart`** (DRAFT, R2c and R2d): member `id` started again on the data directory its last
stop left (`srvDiskImage`, at the stopped incarnation's names `ρ`, in the member's restart bundle
`memberRestartRes`), `bootstrap`'s restart contract
(`bootPremiseR`) in place of a first start's: the member built at its image's starting index
(`memberBuiltR`) at new names `ρ'` that agree with `ρ` where the cluster sees them
(`restartNames`) and a new stand-in environment `E₀'`, with its data directory recorded, from
which `Start` gives the right to stop it again (R2b-2). (Restart S7.4, P4-a of
`notes/restart-s7-probe.md`, approved by etcd-grove-81 2026-11-14) Beside the image, the cluster's
persistent facts at the stopped names (`memberRestartFacts`: the persistent part of `memberBoot`,
which `NewServer.specR` takes at the restarted names and which carry over by `restartNames`); until
then the precondition held none of them, so the triple was not provable. (Restart S7.2',
2026-11-14) `memberBuiltR` is now `NewServer.specR`'s post shape (until then a DRAFT that no restart
could give). (Restart S7.4, 2026-11-14, option (i); restart3 A1, 2026-11-15: deleted) Until restart3
A1 also `NewServer.specR`'s restart-only rows at every image's witnesses (`□ ∀ A σ, srvRestartRows γ id
A σ`), which the fork's window guard made unnecessary. (Restart S7.4, 2026-11-14,
approved by etcd-grove-81) And `ETCD_VERIFY` off (`EtcdVerifyOff`, `NewServer.specR`'s `#Hvoff`):
pure, the environment premise (`HEnv : EtcdVerifyOff`) the closed theorems already take at program
start; a first start's comes in its fresh bundle (`memberFreshRes_verify`), and a driver keeps it from
there for the restart (the restart bundle, what a stop gives back, has none).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Perennial.ProgramLogic.Bounds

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
abbrev BuildServer.spec : Prop :=
  ∀ (N : Nat) (name peerAddr client token : GoString)
    (snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
    (iu : GoString → List _root_.Perennial.net.url.URL) (Uok : BootURLs → Prop)
    (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (id : w64) (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF) (lm : lease.Mode)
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
  apply.backendUnderQuota → storage.diskOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      -- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      -- (2026-11-02, the backend-auth-split stage) the thread's token, `NewServer`'s, given back
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      bootPremise N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      memberBoot γ ctxs ρ E₀ Φs id (m := lm) ∗
      netHttpOk γn id ∗
      -- (2026-11-03, the WAL's API, change 6; 2026-11-05, hub step 7, its start bundle) the
      -- member's WAL directory fresh: a first start
      memberFreshRes name {} γn }}
    (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.BuildServer))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token))
      (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err);
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ memberBuilt s ρ E₀ lg γn id N false (m := lm) ∗
          leaseTTLRowR s ps ∗ srvDataDir s (memberDataDir name) ∗
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ W64 0) }}

/-- **`spec` with `bootstrap`'s contract borrowing a frame `R`** (2026-11-27, restartN's first boots): the
member's `bootPremiseF R` in place of `bootPremise`, `R` in the precondition and given back in the post, on every
path (`NewServer.specGAtA`'s frame). -/
abbrev BuildServer.specF : Prop :=
  ∀ (N : Nat) (name peerAddr client token : GoString)
    (snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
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
  apply.backendUnderQuota → storage.diskOk →
  {{ R ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      -- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      -- (2026-11-02, the backend-auth-split stage) the thread's token, `NewServer`'s, given back
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      bootPremiseF R N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      memberBoot γ ctxs ρ E₀ Φs id (m := lm) ∗
      netHttpOk γn id ∗
      -- (2026-11-03, the WAL's API, change 6; 2026-11-05, hub step 7, its start bundle) the
      -- member's WAL directory fresh: a first start
      memberFreshRes name {} γn }}
    (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.BuildServer))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token))
      (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); R ∗ (
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ memberBuilt s ρ E₀ lg γn id N false (m := lm) ∗
          leaseTTLRowR s ps ∗ srvDataDir s (memberDataDir name) ∗
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ W64 0)) }}

/-- See the file header (`specRestart`). -/
abbrev BuildServer.specRestart : Prop :=
  ∀ (N : Nat) (name peerAddr client token : GoString)
    (snapCount catchUp : w64) (peer : GoSlice) (cluster lg : Loc) (M : GMap GoString GoSlice)
    (iu : GoString → List _root_.Perennial.net.url.URL) (Uok : BootURLs → Prop)
    (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (id : w64) (γ : SrvRaft) (ρ : ReqNames) (γn : NetNames GF)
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
  -- (landing B1, 2026-12-23) the member's name within `NewServer`'s bound, as at a first start
  name.length ≤ 200 →
  apply.backendUnderQuota → storage.diskOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      -- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      -- (2026-11-02, the backend-auth-split stage) the thread's token, `NewServer`'s, given back
      threadTok ∗
      peer ↦*□ [httpURL peerAddr] ∗ cluster ↦$□ M ∗ ([∗map] k ↦ sl ∈ M, sl ↦*□ iu k) ∗
      bootPremiseR N ps bootLog ctxs dir token name Uok id ∗
      context.isClosedchanInit ∗
      -- (hub step 8, S7) the member's restart bundle without addresses: its stop's disk image
      memberRestartRes name {} γn γ ρ id ∗ netHttpOk γn id ∗
      -- (restart S7.4, P4-a) the cluster's persistent facts at the stopped names
      memberRestartFacts γ ρ id ∗
      -- (restart S7.4, 2026-11-14, approved by etcd-grove-81) `ETCD_VERIFY` off for the run
      ⌜EtcdVerifyOff (GF := GF)⌝ }}
    (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.BuildServer))
      (Val #name)) (Val #peer)) (Val #client)) (Val #cluster)) (Val #token))
      (Val #snapCount)) (Val #catchUp)) (Val #lg))
  {{ (s : Loc) (err : GoInterface), RET (PairV #s #err);
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗ ∃ (ρ' : ReqNames) (E₀' : apply.AEnv GF),
          ⌜restartNames ρ ρ'⌝ ∗ memberBuiltR s ρ' E₀' lg γn id N false ∗ srvDataDir s (memberDataDir name) ∗
          srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ W64 0) }}

end spec

end etcdstart
end EtcdGrove
end Perennial
