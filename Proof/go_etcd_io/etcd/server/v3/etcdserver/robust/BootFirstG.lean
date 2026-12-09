/- Lean-first (no Rocq counterpart).

**`bootstrap`'s first-start branch over a generic WAL client and generic data-side modes** (#92 M4 BtF, FCORE; branch
`robust-m4-btf/2026-12-09`). The twin of `BootRestartG.lean`: the port of `bootstrap.wp_proof` (`bootstrap.lean`, the
plain first start over `bootstrapContractF`'s whole fresh areas) to the crash first start's custody, with every
piece of the file system the plain proof takes whole replaced by a generic resource and its law:

* **the directories**: `TouchDirAll(cfg.DataDir)` on `F0` (`bootFirstG.touchD.law`), `TouchDirAll(cfg.MemberDir())`
  from `F0` to the WAL side `Fw` and the snapshot input `Fsn` (`bootFirstG.touchM.law`), `bootstrapSnapshot` from `Fsn`
  to the snapshotter, code's halves of the directories (`dataHalfK`, `bootOkK`'s crash-mode `HrDirs`), the backend
  open's file input `Fx` and a rest `Fr` (`bootFirstG.snap.law`);
* **the WAL**: `wal.Exist(cfg.WALDir())` on `Fw` (`bootFirstG.walExist.law`): `false`, giving `bootstrapStorage`'s
  first-start inputs at the area `a` with `wal.Create.specSrv`'s client updates `Q1`, `Q2` and the open's input `Fx`;
  or `true` (a named blank WAL an earlier attempt left, lead #92: `compLeftAK`'s blank/unnamed cases), then
  `wal.Unsaved` → `true` (`unsaved.law`), `removeBackendDurably` (`rmBackend.law`) and `wal.Discard` (`discard.law`)
  end in the same state (bootstrap.go:77-100); `bootstrapStorage` is already generic in them
  (`bootstrapStorage.spec`, (hNS H7, S1));
* **the backend**: `bootstrapBackend.spec`'s first-start arm with its parameters (`Fx mf D0 Qc0 Qo0 xb`) left generic,
  its laws pre conjuncts (the open's wand, the certificate law) and hypotheses (`fileutil.Exist` on `Fx`, the open
  mode crash-tagged), and CORE's path law `bootPathLaw` (`BootRestartG.lean`) at every inode, giving the record's
  path row and a rest `Qk i0`.

Post: `bootOkK` at the open's crash-mode tag `some i0` and the created WAL `h` (its six rows lent), `Q2 h`, `Qk i0`
and `Fr`. Defs tier: every callee spec is a hypothesis. Status: SCAFFOLD.md, "M4 BtF-CORE".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootWalK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`TouchDirAll(lg, cfg.DataDir)` on `F0`** (`bootFs.touchData.law` with `wal.bootRes cfg` replaced by `F0`): an
error, or `F0` again. -/
def bootFirstG.touchD.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 : IProp GF) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗ F0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
      (Val #cfg.DataDir'))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ F0 }}

/-- **`TouchDirAll(lg, cfg.MemberDir())` from `F0`** (`bootFs.touchMember.law`'s twin): an error, or the WAL side `Fw`
and the snapshot's input `Fsn`. -/
def bootFirstG.touchM.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 Fw Fsn : IProp GF) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗ F0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ Fw ∗ Fsn }}

/-- **`bootstrapSnapshot(cfg)` on `Fsn`** (`bootstrapSnapshot.spec`'s fresh arm's twin): the snapshotter in the
snapshot directory, code's halves of the data, member and snapshot directories' claims (`dataHalfK`, `bootOkK`'s
crash-mode `HrDirs`), the backend file's side before `wal.Exist` `Fx0` and a rest `Fr`. -/
def bootFirstG.snap.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fsn Fx0 Fr : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fsn }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ dataHalfK cfg.DataDir' ∗ Fx0 ∗ Fr }}

/-- **`wal.Exist(cfg.WALDir())` on `Fw`** (`bootFs.walExist.law`'s twin, with the backend file's side `Fx0`): `false`
(no WAL, or one whose name is not durable), giving `bootstrapStorage`'s first-start inputs (the WAL's part at the area
`a` without its disk fragment and crash token, `bootFs.walPartK`, and `wal.Create.specSrv`'s client updates `Q1`, `Q2`
at the member's metadata) and the backend open's file input `Fx`; or `true` (a named blank WAL a crashed earlier
attempt left), `Ft`. -/
def bootFirstG.walExist.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fw Fx0 Fx Ft : IProp GF)
    (a : WalA GF) (id cid : w64) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ Fw ∗ Fx0 }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b;
      ⌜b = false⌝ ∗ bootFs.walPartK cfg a ∗ wal.createUs a id cid Q1 Q2 ∗ Fx ∨ ⌜b = true⌝ ∗ Ft }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` on `Ft`**: the blank WAL holds nothing a `Save` wrote, `(true, nil)`
(`wal.Unsaved.spec`'s blank case, at a file system that does not fail on the WAL directory), and `Fu`. -/
def bootFirstG.unsaved.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Ft Fu : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ Ft }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ⌜b = true ∧ err = GoInterface.nil⌝ ∗ Fu }}

/-- **`removeBackendDurably(cfg)` on `Fu`**: an error, or `Fv` (the backend file gone, durably). -/
def bootFirstG.rmBackend.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fv : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fu }}
    (App (Val (@! removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ Fv }}

/-- **`wal.Discard(cfg.Logger, cfg.WALDir())` on `Fv`**: an error, or the first start's state `walExist.law`'s `false`
arm gives (the WAL discarded: `bootstrapStorage`'s inputs at the area `a`, `Create`'s client, the open's input `Fx`). -/
def bootFirstG.discard.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fv Fx : IProp GF) (a : WalA GF)
    (id cid : w64) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ Fv }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
      ⌜err = interface.nil⌝ ∗ bootFs.walPartK cfg a ∗ wal.createUs a id cid Q1 Q2 ∗ Fx }}

/-- **`fileutil.Exist(cfg.BackendPath())` on the open's file input `Fx`** (`bootstrapBackend.spec`'s first-start
premise, verbatim). -/
def bootFirstG.backendExist.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fx : IProp GF)
    (D0 : backend.Data) (xb : Prop) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
  {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}

end laws

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The callees of the first-start branch** (`bootstrap.wp_proof`'s, but the file-system laws, which are the
theorem's generic laws, and `bootstrapSnapshot`'s, `bootFirstG.snap.law`). -/
structure bootFirstG.callees : Prop where
  hBack : bootstrapBackend.spec (GF := GF) (hG := hG)
  hClus : bootstrapCluster.spec (GF := GF) (hG := hG)
  hStor : bootstrapStorage.spec (GF := GF) (hG := hG)
  hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)
  hRaft : bootstrapRaft.spec (GF := GF) (hG := hG)
  hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG)
  hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG)
  hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG)
  hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG)
  hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG)
  hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)
  hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)

/-- **`bootstrap`'s first-start branch, generic** (the port of `bootstrap.wp_proof`, see the file header): at
`bootstrap.spec`'s premises, the file system's laws on the generic resources (`F0` the start's, `Fw` the WAL side,
`Fsn` the snapshot's input, `Fx` the backend open's file input, `Fr` the rest), the WAL's `Exist` at the area `a` and
`Create`'s client `Q1 Q2`, and the backend's crash-mode open (`mf`, crash-tagged at every inode; `D0` the data the open
finds, `Qc0`/`Qo0` its frames, `xb` what an existing file means; the path law `bootPathLaw` at every inode with the
rest `Qk`): an error, or the record `bootOkK` at the open's tag `some i0` and the created WAL `h` at the area, with
`Q2 h`, `Qk i0` and `Fr`. -/
theorem bootstrap.wp_firstG (hC : bootFirstG.callees (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    -- the file system
    (F0 Fw Fsn Fx0 Fx Fr Ft Fu Fv : IProp GF)
    (hTD : bootFirstG.touchD.law cfg F0) (hTM : bootFirstG.touchM.law cfg F0 Fw Fsn)
    (hSS : bootFirstG.snap.law cfg Fsn Fx0 Fr)
    -- the WAL
    (a : WalA GF) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF)
    (hEx : bootFirstG.walExist.law cfg Fw Fx0 Fx Ft a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') Q1 Q2)
    -- a named blank WAL: `Unsaved` → `true`, the backend removed durably, the WAL discarded
    (hUn : bootFirstG.unsaved.law cfg Ft Fu) (hRm : bootFirstG.rmBackend.law cfg Fu Fv)
    (hDis : bootFirstG.discard.law cfg Fv Fx a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') Q1 Q2)
    -- the backend's open
    (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data) (Qc0 Qo0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop) (Qk : Fs.Ino → IProp GF)
    (hBEx : bootFirstG.backendExist.law cfg Fx D0 xb)
    (hmd : ∀ i : Fs.Ino, (mf.at i).tagOf = some i)
    -- `bootstrap.spec`'s premises
    (Hnf : cfg.UnsafeNoFsync' = false) (Hidr : bootGo.idRaftOk cfg U) (Hune : bootGo.urlsNe U)
    (HU : bootGo.bootURLsPlain U) (Hfips : crypto.fips140.GodebugFips140Off)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (Hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧
          bkImage.bkPreImage D0⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        F0 ∗
        -- the backend open's wand and certificate law (`bootstrapBackend.spec`'s first-start arm) and the path law
        (Fx -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
          backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
        □ (∀ i0 : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (mf.at i0)) ∗
        (∀ i0 : Fs.Ino, bootPathLaw cfg Qo0 i0 mf (Qk i0)) ∗
        srvTermPos γ.cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        (∃ H : http.HttpNet GF, bootNetOk H cfg U) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (i0 : Fs.Ino) (h : WalH GF),
            bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
              (bootGo.dir U cfg.InitialClusterToken') b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ Q2 h ∗ Qk i0 ∗ Fr }} := by
  sorry

end spec

end EtcdGrove
end Perennial
