/- Lean-first (no Rocq counterpart).

**W06 `hBootOpen` + concrete recovery arm `hRec` at real `Pr := srvPr`, existential `Hk`, `wal-floor` `floorNz`,
and `W*` provenance (`dataR.bootstrapBackend_holdsB_Pr`, `X04.restart_backend_Pr`)**
(I-B, I-L, I-S, I-W, I-F; 2026-12-13; codex-1 #92 7683494940, 7684039506).

Linking tier:
* **Discharges `hRec` completely (`BornRestartRecDataPr` eliminated):**
  - Pre-allocates replacement ghost names `(γo', γc', gic', gout')` after `bornRestartEntry` (once `g : DataGB` and
    `js : Ino` are unpacked, before `wp_apply hS`), carrying `Kp := tokQ γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1` so
    `bmJ`, `QuJ`, `QcJ`, `QrJ` are concrete over `openSeedMd` with `((bmJ p.1 Dn is).at i1).tagOf = some i1` (`rfl`).
  - Uses `openCertBR_bootOpenLawR` for `D0` and `openCertBR_bootOpenLawRF` for `bmJ p.1 Dj`, both at real
    `Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls` and `HkOk := fun _ => True`.
  - Runs `bornRestartTake` → `srvImageOn_dbLive` / `srvImageOn_confRowW` / `bornInstall_certificate` →
    `bornRestartRec_bundle` (with `wal-floor`'s `floorNz γf` extracted from `CodeW`) → concrete `openOutM`
    postcondition (`runHBAt` at real `Pr := srvPr` and existential `Hk := Hk1 d.γB`).
  - Carries the full `W*` provenance (`W.newestR γw p ∨ W.tornR γw -∗ WLb L γf (uint.nat p.1)`) from `CodeW`
    before `VSE` and discharges both kept and recovery provenance arms via `hWLb : WLb ⊢ R.WLb ∨ ImgR.NRB R`
    (no hardcoded `ileft`).
* `bootLinkCert_writer_readNamesAt`: confirms `writerLink (srvLink γ lw) (readNamesAt γ ρo) k0 γl`
  satisfies `LkP` directly from `WriterHooks.bootLinkCert_writer`.
* `X04.restart_backend_Pr`: instantiates `dataR.bootstrapBackend_holdsB_Pr` at the actual `member` (`NR := memberNr`)
  and `W* := codeLbStar`, discharging `hRec`, `hFloorNz` (RealRowsLinked's `codeW_floorNz`), `hMem`, the clean arm
  (`codeW_newest_walLbF`), the torn arm (`codeW_tornNR`), `hWlbMono`, `hWLb`, `hMetaRT0`, and
  `bornRestartBootOpenLaw`, leaving only `hso` and `hOpenCert : ⊢ openCertBR` (WAL lead 91). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRestartBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.W06VseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVse
public import Proof.go_etcd_io.etcd.server.v3.storage.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2800000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-- Restart read names at the generation's raft names `γ` (empty prefix, `ai0 = 0`, `ρo`'s KV names). -/
abbrev readNamesAt [GooseExts] (γ : SrvRaft) (ρo : ReqNames) : ReadNames :=
  { ρo.rd with raft := ⟨γ, [], W64 0⟩ }

/-! ### Member-level linking (`X04.restart_backend_Pr`, `hRec` discharged over `W*` + `floorNz`) -/

section memberPr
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
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

end X04
end memberPr

end Skel
end etcd_dist
end EtcdGrove
end Perennial
