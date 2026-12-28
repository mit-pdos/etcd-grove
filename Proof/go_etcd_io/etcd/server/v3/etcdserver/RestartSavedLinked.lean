/-
**A restart keeps its WAL**: `bootstrap`'s two probes (`wal.Exist`, `wal.Unsaved`; the fork's `bootstrap.go:77-100`) from exactly what `bootstrapRestartContract` gives (`InvRestart.lean`), in
both of its cases (#102, "A1", 2026-12-25; Lean-first, no Rocq counterpart). Written as a check for the reviewers of the axiom `bootstrap.wp_proofRestart` (retired 2026-12-28); used by no proof.

Why it matters: `bootstrap` can reach `v3discovery.JoinCluster`, which calls grpc, only without a WAL (`haveWAL` false), for a new cluster with discovery endpoints, and the axiom does not
exclude such endpoints. The fork sets `haveWAL` to false for a WAL that exists too, if `Unsaved` says that nothing was saved in it. These theorems exclude it: `Exist` answers `true`, and
`Unsaved` does not. The pure premise `h` of each is the contract's, copied whole, and the files' row (`srvFilesRTA`) and the area's share (`walAreaHeld`) are the contract's; the rest of its
precondition is not used. The argument `cfg.DedicatedWALDir'` is what `cfg.WALDir()` returns when it is not empty.

What stays by reading: that with a WAL (`haveWAL` true) `bootstrap` does not reach `JoinCluster`.

The first four take the specs of the two functions. The last four are the same with the linked proofs, over no hypothesis: they rest on neither the axiom nor the server `Link`'s pending
entries (`#print axioms`, at the end). Linking tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecEnvSupply

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section saved
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A restart's WAL has something committed**, from the premises of `bootstrap`'s restart contract (`bootstrapRestartContract`, `InvRestart.lean`), in its first case (the
backend at or above the WAL's base): the bootstrap log is not empty and within the committed part. With `wal.Unsaved.wp_filesFw`, `bootstrap` does not discard the WAL. -/
theorem restart_commit_pos {γ : SrvRaft} {σ : StorContents} (h0 : 0 < γ.cl.bootLen) (hc : γ.cl.bootLen ≤ σ.commit) : 0 < σ.commit := by
  omega

/-- The same in the contract's second case (the `.snap.db` recovery): the backend's index is below the WAL's base, which is within the committed part. -/
theorem restart_commit_pos_recover {σ : StorContents} {i : w64} (hi : uint.nat i < σ.b) (hf : walReadFacts σ) : 0 < σ.commit := by
  have := hf.2.2.1; omega

/-- **`Exist` in the contract's first case**: `true`, so `bootstrap` looks at the WAL. -/
theorem wal.Exist.wp_restartContract
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data) (a : WalA GF)
    (h : σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      (clusterVerLogOk L ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} := by
  obtain ⟨-, -, -, hc, -, -, h0, -, -, -, hwd0, -⟩ := h
  have hwd := hwd0
  have hpos : 0 < σ.commit := restart_commit_pos (γ := γ) h0 hc
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro %Φ ⟨#Hpkg, #Hzap, Hfiles, ⟨%qp, Harea⟩⟩ HΦ
  iunfold srvFilesRTA at Hfiles
  icases Hfiles with ⟨⟨%cid, %hdir, Hw⟩, Hb⟩
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %hf⟩
  obtain ⟨hia, hca, -⟩ := hf
  have hT := wal.Exist.wp_filesFw hEx walFilesRT walFilesRT_opens a id cid σ Hs qp hia hpos
  rw [hdir, ← hwd] at hT
  iapply hT $$ [Hw Harea]
  · iframe Hw Harea; iframe #
  inext
  iintro %b ⟨%hb, Hw, Harea⟩
  iapply HΦ
  isplitr
  · ipureintro; exact hb
  isplitr [Harea]
  · iunfold srvFilesRTA
    iframe Hb
    iexists cid
    iframe Hw
    ipureintro; exact hdir
  iexists qp; iexact Harea

/-- **`Unsaved` in the contract's first case** (the backend at or above the WAL's base): not `true`, for `true` needs a blank history (`walBlank`), and `0 < bootLen ≤ σ.commit`. So
`bootstrap` keeps the WAL. The files and the share come back. -/
theorem wal.Unsaved.wp_restartContract
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data) (a : WalA GF)
    (h : σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      (clusterVerLogOk L ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger')) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ⌜b = false⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} := by
  obtain ⟨-, -, -, hc, -, -, h0, -, -, -, hwd0, -⟩ := h
  have hwd := hwd0
  have hpos : 0 < σ.commit := restart_commit_pos (γ := γ) h0 hc
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro %Φ ⟨#Hpkg, #Hzap, Hfiles, ⟨%qp, Harea⟩⟩ HΦ
  iunfold srvFilesRTA at Hfiles
  icases Hfiles with ⟨⟨%cid, %hdir, Hw⟩, Hb⟩
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %hf⟩
  obtain ⟨hia, hca, -⟩ := hf
  have hT := wal.Unsaved.wp_filesFw hUn walFilesRT walFilesRT_opens cfg.Logger' a id cid σ Hs qp hia hca hpos
  rw [hdir, ← hwd] at hT
  iapply hT $$ [Hw Harea]
  · iframe Hw Harea; iframe #
  inext
  iintro %b %err ⟨%hb, Hw, Harea⟩
  iapply HΦ
  isplitr
  · ipureintro; exact hb
  isplitr [Harea]
  · iunfold srvFilesRTA
    iframe Hb
    iexists cid
    iframe Hw
    ipureintro; exact hdir
  iexists qp; iexact Harea

/-- **`Exist` in the contract's second case**, the `.snap.db` recovery. -/
theorem wal.Exist.wp_restartContract_recover
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (a : WalA GF)
    (h : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} := by
  obtain ⟨hi, -, -, hf, -, -, -, -, -, -, hwd0, -⟩ := h
  have hwd := hwd0
  have hpos : 0 < σ.commit := restart_commit_pos_recover hi hf
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro %Φ ⟨#Hpkg, #Hzap, Hfiles, ⟨%qp, Harea⟩⟩ HΦ
  iunfold srvFilesRTA at Hfiles
  icases Hfiles with ⟨⟨%cid, %hdir, Hw⟩, Hb⟩
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %hf⟩
  obtain ⟨hia, hca, -⟩ := hf
  have hT := wal.Exist.wp_filesFw hEx walFilesRT walFilesRT_opens a id cid σ Hs qp hia hpos
  rw [hdir, ← hwd] at hT
  iapply hT $$ [Hw Harea]
  · iframe Hw Harea; iframe #
  inext
  iintro %b ⟨%hb, Hw, Harea⟩
  iapply HΦ
  isplitr
  · ipureintro; exact hb
  isplitr [Harea]
  · iunfold srvFilesRTA
    iframe Hb
    iexists cid
    iframe Hw
    ipureintro; exact hdir
  iexists qp; iexact Harea

/-- **`Unsaved` in the contract's second case**, the `.snap.db` recovery: not `true`, for `i < σ.b ≤ σ.commit`. -/
theorem wal.Unsaved.wp_restartContract_recover
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (a : WalA GF)
    (h : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger')) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ⌜b = false⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} := by
  obtain ⟨hi, -, -, hf, -, -, -, -, -, -, hwd0, -⟩ := h
  have hwd := hwd0
  have hpos : 0 < σ.commit := restart_commit_pos_recover hi hf
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro %Φ ⟨#Hpkg, #Hzap, Hfiles, ⟨%qp, Harea⟩⟩ HΦ
  iunfold srvFilesRTA at Hfiles
  icases Hfiles with ⟨⟨%cid, %hdir, Hw⟩, Hb⟩
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %hf⟩
  obtain ⟨hia, hca, -⟩ := hf
  have hT := wal.Unsaved.wp_filesFw hUn walFilesRT walFilesRT_opens cfg.Logger' a id cid σ Hs qp hia hca hpos
  rw [hdir, ← hwd] at hT
  iapply hT $$ [Hw Harea]
  · iframe Hw Harea; iframe #
  inext
  iintro %b %err ⟨%hb, Hw, Harea⟩
  iapply HΦ
  isplitr
  · ipureintro; exact hb
  isplitr [Harea]
  · iunfold srvFilesRTA
    iframe Hb
    iexists cid
    iframe Hw
    ipureintro; exact hdir
  iexists qp; iexact Harea

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- `wal.Exist.wp_restartContract`, with the function's proof. -/
theorem wal.Exist.wp_restartContract_linked
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data) (a : WalA GF)
    (h : σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      (clusterVerLogOk L ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} :=
  wal.Exist.wp_restartContract (_root_.Perennial.EtcdGrove.walfs.wal.wp_Exist walCodec walSrvMr) _ γ id N σ Hs i L D a h

/-- `wal.Unsaved.wp_restartContract`, with the function's proof. -/
theorem wal.Unsaved.wp_restartContract_linked
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data) (a : WalA GF)
    (h : σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      (clusterVerLogOk L ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger')) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ⌜b = false⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} :=
  wal.Unsaved.wp_restartContract (_root_.Perennial.EtcdGrove.walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply) _ γ id N σ Hs i L D a h

/-- `wal.Exist.wp_restartContract_recover`, with the function's proof. -/
theorem wal.Exist.wp_restartContract_recover_linked
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (a : WalA GF)
    (h : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} :=
  wal.Exist.wp_restartContract_recover (_root_.Perennial.EtcdGrove.walfs.wal.wp_Exist walCodec walSrvMr) _ γ id N σ Hs i D j Ls Ds a h

/-- `wal.Unsaved.wp_restartContract_recover`, with the function's proof. -/
theorem wal.Unsaved.wp_restartContract_recover_linked
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (N : Nat)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel) (Ds : backend.Data) (a : WalA GF)
    (h : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
      membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger')) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ⌜b = false⌝ ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) }} :=
  wal.Unsaved.wp_restartContract_recover (_root_.Perennial.EtcdGrove.walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply) _ γ id N σ Hs i D j Ls Ds a h

end saved

#print axioms wal.Exist.wp_restartContract_linked
#print axioms wal.Unsaved.wp_restartContract_linked
#print axioms wal.Exist.wp_restartContract_recover_linked
#print axioms wal.Unsaved.wp_restartContract_recover_linked

end EtcdGrove
end Perennial
