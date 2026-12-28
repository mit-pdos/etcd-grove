/- Lean-first (no Rocq counterpart).

**Selected-owner restart `bootstrapBackend` + `bootstrapWALFromSnapshot` linked end-to-end**
(I-B, I-L, I-S, I-W, I-F, I-CU; W06 selected-owner port on WAL lead 91's `5605faadfc8`;
codex-1 #92 7685082831, #92 7685303160).

Linking tier:
* `wp_bootstrapBackendVseSel`: links `bootstrapBackend.wp_proofVseSel` + `recoverSnapshot.wp_proofVseSel`
  using `consistentIndex.SetBackend.wp_proofNC`, `bootstrapBackend.metaRT0Q_real`, `storage.wp_OpenBackendIn`,
  `storage.wp_RecoverSnapshotBackendPrIn`, and `Link.lean` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN`.
* `dataR.bootstrapBackend_holdsB_Sel`: proves `dataR.bootstrapBackend.specPrQ ... (1/4)` at `restartDMBSel`,
  `Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls`, and `Lk := writerLink L0 (readNamesAt γ ρo) k0 γl`:
  - Uses `pendingMd` (`SrvLentPending`) for both `md0` and `bmJ`.
  - Discharges `hooksOk` via `hooksOk_server_futR` + `bootLinkCert_writer`, and discharges `applyRetired`
    via `writer_pending_commit` + `kbIcMR`'s `∃ path, γB.db.ns = dbNs path` guard (`openCertBRSel_bootOpenLawRP`/`RFP`).
  - First swap (`SwapAu0`): `bornROpen_swap0` trades `dghostVar π0.wr 1 false` for `ghostVar γ0.cur (1/4) π'`.
  - Recovery reopen (`bmJ`): `bornRestartRec_bundle_sel` retires `ρ0` (`srvLive_retire`) and reclaims
    `ghostVar γA.cur (1/4) γA.ph` from `md0`'s `cmtInvLastR` (abortable `writer_pending_sync` mechanism).
  - Second (mutating) swap (`SwapAu1`): `bornRun_swap1` recovers full `applyThread` via `applyThread_of_Q18`
    and trades `dghostVar πJ.wr 1 false` for `ghostVar γA.cur (1/4) πJ'`.
  - Preserves plain `applyThread`, `bootView`, `BModeF`, `recInv`, `storage.OpenBackend`, and `cmtLastLawR`.
* `X04.restart_backend_Sel`: member instantiation on WAL lead 91's `member`, leaving only `hso` and
  live-only `hOpenCertSel : ⊢ openCertBRSel`.
* `X04.restart_walk_Sel`: composes `X04.restart_backend_Sel` directly into `walFromSnapR_wpQ` (exercising
  `bootMetaAtRT0Q`, `realBRAtQ`, `realMRAtQ`, `mrReadTx_realAtQ`, `bcsBuild_realAtQ`, `borrowBR_realAtQ`,
  and `SetRaftTerm` through to `bootBackendRowsRAtXQ ... (1/4)`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendPrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartHypsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartToCLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCalleesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCatchCalleesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartLawsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVseSel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

/-! ### Part 1: Linked selected-owner `bootstrapBackend.specVseSel` -/

/-! ### Part 2: Generic `dataR.bootstrapBackend_holdsB_Sel` at `restartDMBSel` and `q = 1/4` -/

namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-! ### Part 3: Member-level linking (`X04.restart_backend_Sel` and `X04.restart_walk_Sel`) -/

section memberSel
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-S, I-L. Keep the exact writer returned by the member's backend open. -/
abbrev memberSelectedQd (a : Inputs) (L : GooseLocalGS etcdDistGF) :=
  selectedQd (GF := etcdDistGF) (memberDataNU c d bl i) (image c d bl) sameImage
    (codeLbStar c d i (pinInputs a)) L true

/-- I-B, I-S. Keep the live pin together with the two persistent facts needed by
the next replacement. The path share is separate in restartFactsLaw. -/
def memberSelectedTk (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γA : ApplyNames)
    (γB : BNames) (i0 _J : Ino) (idx : w64) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(selectedActive (memberDataNU c d bl i) (image c d bl) sameImage L γd γf
      (seamLbStar c d i L γf) γB i0 idx γA ∗
    ⌜γA.rd = true⌝ ∗ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb)

/-- I-S. Only the receipt and the tickets depend on the names chosen by open. -/
def memberSelectedSeam (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let tk := memberSelectedTk c d bl i L γd γf γA
  { (seams G π bl c d i L γw γd γf) with
    Qb := seamQb c d bl i L γw γd γf (memberSelectedQd c d bl i a L γA γd γf)
    Tk := tk
    TkS := fun s _ γB i0 J idx =>
      iprop(tk γB i0 J idx ∗ srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd) }

end X04
end memberSel

end Skel
end etcd_dist
end EtcdGrove
end Perennial
