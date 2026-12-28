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

Post: `bootOkK` at the open's crash-mode tag `some i0` and the created WAL `h` (its six rows lent), `Q2 h`, `Qk k i0`
at some index `k` and `Fr`. (#92 7563300177) The open's parameters are indexed by `κ` (the data state the open finds;
the two paths reach `∃ k, Fx k`), each `Fx k` giving the pre-image of `D0 k`. (#92 7563477428) `Unsaved` is
three-armed; its `(false, nil)` and error arms both run the `haveWAL` path, on `Fh ∨ Fe`. Defs tier: every callee spec is a hypothesis. Status: SCAFFOLD.md, "M4 BtF-CORE".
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
abbrev bootFirstG.touchD.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 : IProp GF) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗ F0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
      (Val #cfg.DataDir'))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ F0 }}

/-- **`TouchDirAll(lg, cfg.MemberDir())` from `F0`** (`bootFs.touchMember.law`'s twin): an error, or the WAL side `Fw`
and the snapshot's input `Fsn`. -/
abbrev bootFirstG.touchM.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 Fw Fsn : IProp GF) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗ F0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ Fw ∗ Fsn }}

/-- **`bootstrapSnapshot(cfg)` on `Fsn`** (`bootstrapSnapshot.spec`'s fresh arm's twin): the snapshotter in the
snapshot directory, code's halves of the data, member and snapshot directories' claims (`dataHalfK`, `bootOkK`'s
crash-mode `HrDirs`), the backend file's side before `wal.Exist` `Fx0` and a rest `Fr`. -/
abbrev bootFirstG.snap.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fsn Fx0 Fr : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fsn }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ dataHalfK cfg.DataDir' ∗ Fx0 ∗ Fr }}

/-- **`wal.Exist(cfg.WALDir())` on `Fw`** (`bootFs.walExist.law`'s twin, with the backend file's side `Fx0`): `false`
(no WAL, or one whose name is not durable), giving `bootstrapStorage`'s first-start inputs (the WAL's part at the area
`a` without its disk fragment and crash token, `bootFs.walPartK`, and `wal.Create.specSrv`'s client updates `Q1`, `Q2`
at the member's metadata) and the backend open's file input `Fx`; or `true` (a named blank WAL a crashed earlier
attempt left), `Ft`. -/
abbrev bootFirstG.walExist.law {κ : Type} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Fw Fx0 : IProp GF) (Fx : κ → IProp GF) (Ft : IProp GF) (a : WalA GF) (id cid : w64) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ Fw ∗ Fx0 }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b;
      ⌜b = false⌝ ∗ bootFs.walPartK cfg a ∗ wal.createUs a id cid Q1 Q2 ∗ (∃ k, Fx k) ∨ ⌜b = true⌝ ∗ Ft }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` on `Ft`**, three arms (proving-3 #92 7562655228, 7563477428): the blank
WAL holds nothing a `Save` wrote, `(true, nil)`, and `Fu`; or (WT-1, `nonissues/etcd-wal-torn-type-byte-unbootable.md`:
a state frame whose type byte is torn to 0) `(false, nil)` and `Fh`; or an error (a bad tail that need not be torn),
and `Fe`. Go keeps the WAL on both of the last two (bootstrap.go:89-101): the `haveWAL` path's resources. -/
abbrev bootFirstG.unsaved.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Ft Fu Fh Fe : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ Ft }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      ⌜b = true ∧ err = GoInterface.nil⌝ ∗ Fu ∨ ⌜b = false ∧ err = GoInterface.nil⌝ ∗ Fh ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ Fe }}

/-- **The `haveWAL` path on WT-1's disk, its backend**: `bootstrapBackend(cfg, true)` on `Fh`: an error, or `Fh1` at the
record `bkl`. -/
abbrev bootFirstG.haveBackend.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fh : IProp GF)
    (Fh1 : Loc → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fh }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ Fh1 bkl }}

/-- **The `haveWAL` path on WT-1's disk, the WAL directory's probe**: `fileutil.IsDirWriteable(cfg.WALDir())` on
`Fh1 bkl`: an error, or `Fh2 bkl`. -/
abbrev bootFirstG.haveDirW.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fh1 Fh2 : Loc → IProp GF) :
    Prop :=
  ∀ bkl : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fh1 bkl }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ Fh2 bkl }}

/-- **The `haveWAL` path on WT-1's disk ends in `Fatal`** (`tornTail_storeR`'s pattern): `bootstrapWALFromSnapshot(cfg,
bkl)` on `Fh2 bkl` does not return (`ReadAll` fails on the type-0 frame, `openWALFromSnapshot`'s `Fatal`). -/
abbrev bootFirstG.haveTorn.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fh2 : Loc → IProp GF) : Prop :=
  ∀ bkl : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fh2 bkl }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}

/-- **`removeBackendDurably(cfg)` on `Fu`**: an error, or `Fv` (the backend file gone, durably). -/
abbrev bootFirstG.rmBackend.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fv : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fu }}
    (App (Val (@! removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ Fv }}

/-- **`wal.Discard(cfg.Logger, cfg.WALDir())` on `Fv`**: an error, or the first start's state `walExist.law`'s `false`
arm gives (the WAL discarded: `bootstrapStorage`'s inputs at the area `a`, `Create`'s client, the open's input `Fx`). -/
abbrev bootFirstG.discard.law {κ : Type} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fv : IProp GF)
    (Fx : κ → IProp GF) (a : WalA GF)
    (id cid : w64) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ Fv }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
      ⌜err = interface.nil⌝ ∗ bootFs.walPartK cfg a ∗ wal.createUs a id cid Q1 Q2 ∗ (∃ k, Fx k) }}

/-- **`fileutil.Exist(cfg.BackendPath())` on the open's file input `Fx`** (`bootstrapBackend.spec`'s first-start
premise, verbatim). -/
abbrev bootFirstG.backendExist.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fx : IProp GF)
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
  hErr : zap.Error.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)

/-- **The callees' posts join into `bootOkK` at a crash-mode tag** (`bootOk_of_parts` at `some i0` and the created WAL
`h`: the WAL lent, `wal.bootOkL` and the area's share; the backend's post at the tag; code's share of the path's claim;
code's halves of the directories, `dataHalfK`). -/
theorem bootOkK_of_partsF (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (N : Nat) (b : Loc) (bs : bootstrappedServer) (sto : bootstrappedStorage)
    (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
    (h : WalH GF)
    (hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot)
    (hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken')
    (hok : bootGo.membersOk cfg U) (hid : bc.nodeID' = bootGo.id cfg U)
    (hrm : bc.remotes' = slice.nil) (hD : bootBackendData γA d D) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.bootOkL cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' h ∗
      walAreaHeld h.toWalA 1 ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuilt cfg U bv ∗ bootClusterDone U cfg bc.cl' d.be ∗
      bootBackendRows cfg bk γA cil d γ.cl (Lk := Lk)
        (Hp := iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
      backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be (bootGo.withMemBkts D)
        (some i0) ∗
      -- (claim tie step 4) the apply thread's half of the backend's claim ghost, at `D`'s claim (`bootOkK`'s `Hck`)
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D) ∗
      dataHalfK cfg.DataDir' ⊢
    bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
      (bootGo.dir U cfg.InitialClusterToken') b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) := by
  obtain ⟨hm0, hrk0, hkv, hdr, hme⟩ := bootBackendData_withMemBkts γA d D hD
  obtain ⟨-, hnd, hnz, hin⟩ := hok
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, HwL, Harea, #Hss, Hr, Hcl, Hbe, Hnew, Hck, HrDirs⟩
  ihave Hck : dghostVar (GF := GF) γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) $$ [Hck]
  · rw [claimOfP_none (bootBackendData_claim0 hD)]; iexact Hck
  iunfold bootRaftBuilt at Hr
  iNamed Hr
  iunfold bootClusterDone at Hcl
  iNamed Hcl
  iunfold bootBackendRows at Hbe
  iNamed Hbe
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  ihave Hwal : iprop(∃ h' : WalH GF, ⌜(some h : Option (WalH GF)) = none ∨ some h = some h'⌝ ∗
      wal.bootOkL cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' h' ∗
      (∃ qp, walAreaHeld h'.toWalA qp)) $$ [HwL Harea]
  · iexists h; iframe HwL; isplitr
    · ipureintro; exact Or.inr rfl
    · iexists 1; iexact Harea
  iunfold bootOkK
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, pv, bootGo.ps U cfg.InitialClusterToken', [],
    bootGo.cid U cfg.InitialClusterToken', cil, γA, d, bootGo.withMemBkts D
  rw [hmem]
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hwal Hss Hc Hlok Hreg Hrauth Hmlock Hlog0 Hend Hsnone
    Hfresh Hpeers Hctx Hcl Hrc Hrcd Hcid Hclg Hvcn Hrms Hmembers HclBe Hmem HisCI HbtEnd
    Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt Hnew Hck Hlate Hpath Hbfile Hsmeta HrDirs
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr
  · iexact Hprt
  isplitr
  · ipureintro
    exact ⟨hcfg, hhb, hlg, hcid, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr
  · ipureintro; exact Hlty
  isplitr
  · ipureintro; exact Hγsz
  isplitr
  · ipureintro; exact hid
  isplitr
  · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact Hclnn
  isplitr
  · ipureintro; exact Hci
  isplitr
  · ipureintro; exact HγB
  isplitr
  · ipureintro; exact Hbe
  isplitr
  · ipureintro; exact ⟨hm0, hrk0⟩
  isplitr
  · ipureintro; exact hkv
  isplitr
  · ipureintro; exact hdr
  ipureintro; exact hme

/-- **`bootstrap.wp_firstG` with the members given or discovered**: the configuration's own cluster is `U0`, and the booted
cluster is `U`, which `bootSrc cfg U0 U` (lent) gives; `wp_firstG` is the case `U0 = U` with no discovery endpoints. -/
theorem bootstrap.wp_firstGSrc (D : Prop) (hClus : bootstrapCluster.specFreshSrcErr errNe D (GF := GF) (hG := hG))
    (hC : bootFirstG.callees (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    -- the file system
    {κ : Type} (F0 Fw Fsn Fx0 : IProp GF) (Fx : κ → IProp GF) (Fr Ft Fu Fv Fh : IProp GF) (Fh1 Fh2 : Loc → IProp GF)
    (hTD : bootFirstG.touchD.law cfg F0) (hTM : bootFirstG.touchM.law cfg F0 Fw Fsn)
    (hSS : bootFirstG.snap.law cfg Fsn Fx0 Fr)
    -- the WAL
    (a : WalA GF) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF)
    (hEx : bootFirstG.walExist.law cfg Fw Fx0 Fx Ft a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') Q1 Q2)
    -- a named blank WAL: `Unsaved` → `true`, the backend removed durably, the WAL discarded
    (Fe : IProp GF) (hUn : bootFirstG.unsaved.law cfg Ft Fu Fh Fe)
    -- WT-1 (`Unsaved` not `(true, nil)`): the `haveWAL` path, which ends in `Fatal`
    (hHB : bootFirstG.haveBackend.law cfg iprop(Fh ∨ Fe) Fh1) (hDW : bootFirstG.haveDirW.law cfg Fh1 Fh2)
    (hTorn : bootFirstG.haveTorn.law cfg Fh2)
    (hRm : bootFirstG.rmBackend.law cfg Fu Fv)
    (hDis : bootFirstG.discard.law cfg Fv Fx a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') Q1 Q2)
    -- the backend's open
    -- (#92 7563300177) indexed by `κ` (the data state the open finds: `removeBackendDurably`'s path reaches another one
    -- than `Exist`'s `false`), each index's pre-image a consequence of its input `Fx k`
    (mf : BModeF HasLC.hasLC GF) (D0 : κ → backend.Data)
    -- (#92 item 8) `Qs0` the open's frame once the backend's directory is synced (`bootstrapBackend`'s `!beExist`)
    (Qc0 Qo0 Qs0 : κ → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : κ → Prop)
    (Qk : κ → Fs.Ino → IProp GF)
    (hBEx : ∀ k, bootFirstG.backendExist.law cfg (Fx k) (D0 k) (xb k))
    (hPre : ∀ k, Fx k ⊢ ⌜bkImage.bkPreImage (D0 k)⌝)
    (hmd : ∀ i : Fs.Ino, (mf.at i).tagOf = some i)
    -- `bootstrap.spec`'s premises
    (Hnf : cfg.UnsafeNoFsync' = false) (Hidr : bootGo.idRaftOk cfg U) (Hune : bootGo.urlsNe U)
    (HD : cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len ≠ W64 0 → D) (HU : bootGo.bootURLsPlain U0) (Hfips : crypto.fips140.GodebugFips140Off)
    (HiOk0 : bootGo.initMapOk U0 cfg.InitialClusterToken') (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (Hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken')
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜bootCfgOk cfg ∧ bootCfgNew cfg U0 ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U0 ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        F0 ∗
        -- the backend open's wand and certificate law (`bootstrapBackend.spec`'s first-start arm) and the path law
        (∀ k, Fx k -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
          backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' (D0 k) (Qc0 k) (Qo0 k) P W Pk mf) ∗
        □ (∀ i0 : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (mf.at i0)) ∗
        -- (#92 item 8) the open's sync law, and the path law at the frame the open leaves (`bootQoS`)
        (∀ k, bootSyncLaw mf (Qo0 k) (Qs0 k)) ∗
        (∀ k (be : Bool) (i0 : Fs.Ino), bootPathLaw cfg (bootQoS be (Qo0 k) (Qs0 k)) i0 mf (Qk k i0)) ∗
        srvTermPos γ.cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        (∃ H : http.HttpNet GF, bootNetOk H cfg U0) ∗ bootSrc cfg U0 U }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); bootSrc cfg U0 U ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (i0 : Fs.Ino) (h : WalH GF),
            bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
              (bootGo.dir U cfg.InitialClusterToken') b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ Q2 h ∗ (∃ k, Qk k i0) ∗ Fr) }} := by
  have hRaft := bootstrapRaft.spec_fresh hC.hRaft
  have hStor := bootstrapStorage.spec_freshK hC.hStor
  wp_start as ⟨%Hpure, #Hzlg, Hfg, Hvoff, #Hro, Hrauth, HF0, Hopen, #Hic, Hsync, #Hpl, #Htp, HLB, HIr, #Hnet, Hsrc⟩
  icases Hnet with ⟨%Hn, #Hnet⟩
  obtain ⟨Hcok, Hfresh, Hwb, Hdb⟩ := Hpure
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  -- `TouchDirAll(cfg.DataDir)`
  wp_apply (hTD cfg.Logger') $$ [HF0] as %terr Ht
  · iframe HF0; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, HF0⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Hsrc
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  have Hfits : Fs.DirFits cfg.DataDir' := Hfresh.2.2
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := by have := Hfits.1; omega
  wp_auto
  -- `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (hTM cfg.Logger') $$ [HF0] as %terr Ht
  · iframe HF0; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, HFw, HFsn⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Hsrc
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- `bootstrapSnapshot(cfg)`
  wp_apply hSS $$ [HFsn] as %ss ⟨#Hss, Hhalf, HFx0, HFr⟩
  · iframe HFsn; try iframe #
  -- `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `wal.Exist(cfg.WALDir())`
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply hEx $$ [HFw HFx0] as %hb Hex
  · iframe HFw HFx0; try iframe #
  icases Hex with (⟨%Hb, Hwp, Hcu, HFx⟩ | ⟨%Hb, HFt⟩)
  rotate_left
  · -- a named blank WAL: `Unsaved` → `true`, `removeBackendDurably`, `Discard`
    subst Hb
    wp_auto
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
    · iframe DedicatedWALDirF
    wp_apply hUn $$ [HFt] as %ub %uerr Hu
    · iframe HFt; try iframe #
    icases Hu with (⟨%Hub, HFu⟩ | Hhe)
    rotate_right
    · -- WT-1 (`(false, nil)`) or an error (#92 7563477428): Go keeps the WAL, the `haveWAL` path, which does not
      -- return
      ihave Hhe : iprop(⌜ub = false ∨ uerr ≠ GoInterface.nil⌝ ∗ (Fh ∨ Fe)) $$ [Hhe]
      · icases Hhe with (⟨%Hub, HFh⟩ | ⟨%Hub, HFe⟩)
        · isplitr
          · ipureintro; exact Or.inl Hub.1
          ileft; iexact HFh
        · isplitr
          · ipureintro; exact Or.inr Hub
          iright; iexact HFe
      icases Hhe with ⟨%Hub, HFh⟩
      try wp_auto
      wp_join at next with [unsaved uerr]
      · cases uerr with
        | nil =>
          obtain rfl : ub = false := Hub.resolve_right (fun h => h rfl)
          wp_auto
          wp_join_done
        | ok ue =>
          wp_auto
          wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWDw
          · iframe DedicatedWALDirF
          wp_apply hC.hStr as %f1 -
          wp_apply hC.hErr as %f2 -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl -
          wp_auto
          wp_apply hC.hWarn
          · iexact Hzlg
          wp_join_done
      wp_apply hHB $$ [HFh] as %bkl %berr Hb
      · iframe HFh; try iframe #
      icases Hb with (%Hne | ⟨%Heq, HFh1⟩)
      · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
          cases berr with
          | nil => exact absurd rfl Hne
          | ok bi => exact ⟨bi, rfl⟩
        wp_auto
        iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
      subst Heq
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWDh
      · iframe DedicatedWALDirF
      wp_apply (hDW bkl) $$ [HFh1] as %werr ⟨#Hwe, HFh2⟩
      · iframe HFh1; try iframe #
      cases werr with
      | ok wi =>
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %asl ⟨Hasl, -⟩
        wp_auto
        ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
        rw [show (go!"cannot write to WAL directory: %w" : GoString) =
          go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
        wp_apply (hC.hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
          $$ [Hasl] as %e0 -
        · iframe Hasl Hwe'
        iapply HΦ
        iframe Hsrc
        ileft; ipureintro; exact fun h => nomatch h
      | nil =>
      wp_auto
      wp_apply hC.hInfo
      · iexact Hzlg
      wp_apply (hTorn bkl) $$ [HFh2] as %bw %e Hf
      · iframe HFh2; try iframe #
      iexfalso; iexact Hf
    obtain ⟨rfl, rfl⟩ := Hub
    wp_auto
    wp_apply hRm $$ [HFu] as %rerr Hr
    · iframe HFu; try iframe #
    icases Hr with (⟨%Hne, #Hre⟩ | ⟨%Heq, HFv⟩)
    · obtain ⟨ri, rfl⟩ : ∃ ri, rerr = GoInterface.ok ri := by
        cases rerr with
        | nil => exact absurd rfl Hne
        | ok ri => exact ⟨ri, rfl⟩
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      rw [show (go!"cannot remove the backend of an unsaved WAL: %w" : GoString) =
        go!"cannot remove the backend of an unsaved WAL: " ++ go!"%w" from rfl]
      wp_apply (hC.hWrap go!"cannot remove the backend of an unsaved WAL: " _ ri (DFrac.own 1) (by decide))
        $$ [$Hasl $Hre] as %e0 -
      iapply HΦ
      iframe Hsrc
      ileft; ipureintro; exact fun h => nomatch h
    subst Heq
    wp_auto
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
    · iframe DedicatedWALDirF
    wp_apply hDis $$ [HFv] as %derr Hd
    · iframe HFv; try iframe #
    icases Hd with (⟨%Hne, #Hde⟩ | ⟨%Heq, Hwp, Hcu, HFx⟩)
    · obtain ⟨di, rfl⟩ : ∃ di, derr = GoInterface.ok di := by
        cases derr with
        | nil => exact absurd rfl Hne
        | ok di => exact ⟨di, rfl⟩
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      rw [show (go!"cannot discard the unsaved WAL: %w" : GoString) =
        go!"cannot discard the unsaved WAL: " ++ go!"%w" from rfl]
      wp_apply (hC.hWrap go!"cannot discard the unsaved WAL: " _ di (DFrac.own 1) (by decide))
        $$ [$Hasl $Hde] as %e0 -
      iapply HΦ
      iframe Hsrc
      ileft; ipureintro; exact fun h => nomatch h
    subst Heq
    wp_auto
    -- `bootstrapBackend(cfg, false)`: the first-start arm at the open mode `mf`
    icases HFx with ⟨%k, HFx⟩
    icases persistent_entails_left (hPre k) $$ HFx with ⟨HFx, %Hpre⟩
    ispecialize Hopen $$ %k
    ispecialize Hsync $$ %k
    ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
    · iintro %_; itrivial
    have hBk := bootstrapBackend.spec_T hC.hBack cfg false none N γ.cl Lk Ir false (fun _ _ => iprop(True)) (Fx k) mf (D0 k) (Qc0 k) (Qo0 k)
      (Qs0 k) (xb k) Hlen Hcok Hwb Hdb bootQMono_true (fun _ => hBEx k)
    simp only at hBk
    wp_apply hBk
      $$ [Hfg Hvoff HFx Hopen Hsync HLB HIr HQt] as %bkl %berr Hb
    · iframe Hfg Hvoff HLB HIr HQt; iframe #
      iframe HFx Hopen Hsync; iframe #
      ipureintro; exact Hpre
    icases Hb with (⟨%Hne, -⟩ | ⟨%Heq, %bk, %γA, %cil, %d, %D, %i0, Hbk, %Hbk0, Hrows, Hnew, Hwbt⟩)
    · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
        cases berr with
        | nil => exact absurd rfl Hne
        | ok bi => exact ⟨bi, rfl⟩
      wp_auto
      iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
    subst Heq
    wp_auto
    obtain ⟨Hsn, HbD, -⟩ := Hbk0
    rw [hmd i0] at *
    iunfold bootBackendRows at Hrows
    iNamed Hrows
    -- the record's path row from the open's output (`bootPathLaw`), with the open's tag
    ihave HpL := Hpl $$ %k %(bk.beExist') %i0
    iunfold bootPathLaw at HpL
    ihave Hpp := HpL $$ %d.γB %d.P %(fun _ => mvcc.api.mvccW d.gx)
      %(fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) [Hpath]
    · try simp only [hmd]
      iexact Hpath
    imod Hpp with ⟨Hpath, HQk⟩
    try simp only [hmd, bootPathRow] at *
    -- `bootstrapCluster(cfg, nil, prt)`
    wp_apply hC.hInfo
    · iexact Hzlg
    wp_apply (hClus cfg U0 U Hn prt Hfresh HD HU Hfips HiOk0 HiOk) $$ [Hsrc] as %c %cerr ⟨Hsrc, Hc⟩
    · iframe #; iframe Hsrc
    icases Hc with (%Hne | ⟨%Heq, %bc, Hc, %Hbc, Hcb⟩)
    · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
        cases cerr with
        | nil => exact absurd rfl Hne
        | ok ci => exact ⟨ci, rfl⟩
      wp_auto
      iunfold bootBackendNewM at Hnew
      icases Hnew with ⟨Hnew, -⟩
      iunfold backend.newPostKM at Hnew
      icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
      ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
      iunfold bootLeft at Hleft
      icases Hleft with ⟨-, Hopen⟩
      ipersist Hbk
      wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True)) d.be (some i0)) $$ [Hopen]
      · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
      iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
    subst Heq
    wp_auto
    -- `bootstrapStorage(cfg, backend, nil, cluster)`
    wp_apply hC.hInfo
    · iexact Hzlg
    iunfold clusterBuilt at Hcb
    icases Hcb with ⟨%ms, %lgc, %rp, %dp, %Hclnn0, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
      Hrmm, Hdg, Hdgv, Hml, Hvc⟩
    have hSt := hStor cfg bkl c bc (DFrac.own 1) (DFrac.own 1) (bootGo.cid U cfg.InitialClusterToken') a Q1 Q2 Hnf
    rw [Hbc.1] at hSt
    wp_apply hSt $$ [Hwp Hcu Hc Hcid] as %sl ⟨%sto, %bw, Hs, Hbw, %Hsto, Hwal, Hc, Hcid⟩
    · iframe Hwp Hcu Hc Hcid; iframe #
    -- `cluster.Finalize(cfg, s)`
    obtain ⟨hstob, hbwlg, hhw, hst, hents, hsnap, hmeta⟩ := Hsto
    ihave Hbk : (sto.backend' ↦ bk : IProp GF) $$ [Hbk]
    · rw [hstob]; iexact Hbk
    iunfold bootBackendNewM at Hnew
    icases Hnew with ⟨Hnew, Hck⟩
    have hF := hC.hFin cfg U c sl bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some i0)
      (fun _ => ⟨Hbc.2.2, HiOk, Hbc.1⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true)
      Hbe.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [hhw, Bool.false_eq_true, ↓reduceIte] at hF
    wp_apply hF $$ [Hc Hs Hbk Hbw Hnew Hwbt Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc]
      as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, HtM, Hfin⟩
    · iframe Hc Hs Hbk Hbw Hwbt; iframe #
      isplitr [Hnew]
      · iunfold clusterBuilt
        iexists ms, lgc, rp, dp
        isplitr
        · ipureintro; exact Hclnn0
        iframe Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc Hlgok
      iexact Hnew
    ihave Hnew := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ $$ [Hnew HtM]
    · iframe Hnew HtM
    icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
    · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
        cases ferr with
        | nil => exact absurd rfl Hne
        | ok fi => exact ⟨fi, rfl⟩
      wp_auto
      iunfold backend.newPostKM at Hnew
      icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
      ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
      iunfold bootLeft at Hleft
      icases Hleft with ⟨-, Hopen⟩
      ihave Hbk : (bkl ↦ bk : IProp GF) $$ [Hbk]
      · rw [← hstob]; iexact Hbk
      ipersist Hbk
      wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True)) d.be (some i0)) $$ [Hopen]
      · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
      iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
    subst Heq
    wp_auto
    -- `bootstrapRaft(cfg, cluster, s.wal)`
    wp_apply hC.hInfo
    · iexact Hzlg
    iunfold bootClusterDone at Hdone
    iNamed Hdone
    icases Hmem with ⟨Hmem, Hvt⟩
    wp_apply (hRaft cfg U c sto.wal' bc bw (DFrac.own 1) (DFrac.own 1) Hfresh.1 Hcok Hbc.2.2 Hidr Hune hhw hst
        hents hsnap) $$ [Hc Hbw Hrauth Hmem] as %rl ⟨%bv, Hr, Hraft, Hc, Hbw, Hmem⟩
    · iframe Hc Hbw Hrauth Hmem; iframe #
    icombine Hmem Hvt as Hmem
    -- the record, and `bootOkK` from its parts
    iapply HΦ
    iframe Hsrc
    iright
    isplitr
    · ipureintro; rfl
    obtain ⟨bl, hB, hboot⟩ := Hlog
    have hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot := by
      rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hB
    iunfold wal.bootOkQ at Hwal
    icases Hwal with ⟨%h, %Hha, HwL, Harea, HQ2⟩
    iexists i0, h
    ihave HQk : iprop(∃ k, Qk k i0) $$ [HQk]
    · iexists k; iexact HQk
    iframe HQ2 HQk HFr
    isplitl
    rotate_left
    · ipureintro; exact Hha
    iapply (bootOkK_of_partsF cfg U γ N _ _ sto bk bw bc bv γA cil d D i0 h Hvs hlog Hmem Hbc.2.2 Hbc.1
      Hbc.2.1 HbD Lk Ir)
    isplitl [«$r0»]
    · iexact «$r0»
    isplitl [Hs]
    · iexact Hs
    isplitl [Hbk]
    · iexact Hbk
    isplitl [Hbw]
    · iexact Hbw
    isplitl [Hc]
    · iexact Hc
    isplitl [Hr]
    · iexact Hr
    isplitr
    · iexact HprtOk
    isplitl [HwL]
    · rw [← Hbc.1]; iexact HwL
    isplitl [Harea]
    · rw [Hha]; iexact Harea
    isplitr
    · iexact Hss
    isplitl [Hraft]
    · iexact Hraft
    isplitl [Hvcn HclBe Hmem]
    · iunfold bootClusterDone
      iframe Hvcn HclBe Hmem Hcl Hrc Hrcd Hcid Hclg Hmembers
      try (ipureintro; exact Hclnn)
    isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
    · iunfold bootBackendRows
      iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HmetaSnap HhkAt Hbfile
      ipureintro; exact ⟨Hci, HγB, Hbe⟩
    isplitl [Hnew]
    · iexact Hnew
    isplitl [Hck]
    · iexact Hck
    iexact Hhalf
  subst Hb
  wp_auto
  -- `bootstrapBackend(cfg, false)`: the first-start arm at the open mode `mf`
  icases HFx with ⟨%k, HFx⟩
  icases persistent_entails_left (hPre k) $$ HFx with ⟨HFx, %Hpre⟩
  ispecialize Hopen $$ %k
  ispecialize Hsync $$ %k
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  have hBk := bootstrapBackend.spec_T hC.hBack cfg false none N γ.cl Lk Ir false (fun _ _ => iprop(True)) (Fx k) mf (D0 k) (Qc0 k) (Qo0 k)
    (Qs0 k) (xb k) Hlen Hcok Hwb Hdb bootQMono_true (fun _ => hBEx k)
  simp only at hBk
  wp_apply hBk
    $$ [Hfg Hvoff HFx Hopen Hsync HLB HIr HQt] as %bkl %berr Hb
  · iframe Hfg Hvoff HLB HIr HQt; iframe #
    iframe HFx Hopen Hsync; iframe #
    ipureintro; exact Hpre
  icases Hb with (⟨%Hne, -⟩ | ⟨%Heq, %bk, %γA, %cil, %d, %D, %i0, Hbk, %Hbk0, Hrows, Hnew, Hwbt⟩)
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  obtain ⟨Hsn, HbD, -⟩ := Hbk0
  rw [hmd i0] at *
  iunfold bootBackendRows at Hrows
  iNamed Hrows
  -- the record's path row from the open's output (`bootPathLaw`), with the open's tag
  ihave HpL := Hpl $$ %k %(bk.beExist') %i0
  iunfold bootPathLaw at HpL
  ihave Hpp := HpL $$ %d.γB %d.P %(fun _ => mvcc.api.mvccW d.gx)
    %(fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) [Hpath]
  · try simp only [hmd]
    iexact Hpath
  imod Hpp with ⟨Hpath, HQk⟩
  try simp only [hmd, bootPathRow] at *
  -- `bootstrapCluster(cfg, nil, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  wp_apply (hClus cfg U0 U Hn prt Hfresh HD HU Hfips HiOk0 HiOk) $$ [Hsrc] as %c %cerr ⟨Hsrc, Hc⟩
  · iframe #; iframe Hsrc
  icases Hc with (%Hne | ⟨%Heq, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNewM at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True)) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
    iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `bootstrapStorage(cfg, backend, nil, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  iunfold clusterBuilt at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, %Hclnn0, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
    Hrmm, Hdg, Hdgv, Hml, Hvc⟩
  have hSt := hStor cfg bkl c bc (DFrac.own 1) (DFrac.own 1) (bootGo.cid U cfg.InitialClusterToken') a Q1 Q2 Hnf
  rw [Hbc.1] at hSt
  wp_apply hSt $$ [Hwp Hcu Hc Hcid] as %sl ⟨%sto, %bw, Hs, Hbw, %Hsto, Hwal, Hc, Hcid⟩
  · iframe Hwp Hcu Hc Hcid; iframe #
  -- `cluster.Finalize(cfg, s)`
  obtain ⟨hstob, hbwlg, hhw, hst, hents, hsnap, hmeta⟩ := Hsto
  ihave Hbk : (sto.backend' ↦ bk : IProp GF) $$ [Hbk]
  · rw [hstob]; iexact Hbk
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hF := hC.hFin cfg U c sl bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (DFrac.own 1) (DFrac.own 1)
    (DFrac.own 1) (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some i0)
    (fun _ => ⟨Hbc.2.2, HiOk, Hbc.1⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true)
    Hbe.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at hF
  wp_apply hF $$ [Hc Hs Hbk Hbw Hnew Hwbt Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc]
    as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, HtM, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hwbt; iframe #
    isplitr [Hnew]
    · iunfold clusterBuilt
      iexists ms, lgc, rp, dp
      isplitr
      · ipureintro; exact Hclnn0
      iframe Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc Hlgok
    iexact Hnew
  ihave Hnew := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ $$ [Hnew HtM]
  · iframe Hnew HtM
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ihave Hbk : (bkl ↦ bk : IProp GF) $$ [Hbk]
    · rw [← hstob]; iexact Hbk
    ipersist Hbk
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True)) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
    iapply HΦ; iframe Hsrc; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  iunfold bootClusterDone at Hdone
  iNamed Hdone
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply (hRaft cfg U c sto.wal' bc bw (DFrac.own 1) (DFrac.own 1) Hfresh.1 Hcok Hbc.2.2 Hidr Hune hhw hst
      hents hsnap) $$ [Hc Hbw Hrauth Hmem] as %rl ⟨%bv, Hr, Hraft, Hc, Hbw, Hmem⟩
  · iframe Hc Hbw Hrauth Hmem; iframe #
  icombine Hmem Hvt as Hmem
  -- the record, and `bootOkK` from its parts
  iapply HΦ
  iframe Hsrc
  iright
  isplitr
  · ipureintro; rfl
  obtain ⟨bl, hB, hboot⟩ := Hlog
  have hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot := by
    rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hB
  iunfold wal.bootOkQ at Hwal
  icases Hwal with ⟨%h, %Hha, HwL, Harea, HQ2⟩
  iexists i0, h
  ihave HQk : iprop(∃ k, Qk k i0) $$ [HQk]
  · iexists k; iexact HQk
  iframe HQ2 HQk HFr
  isplitl
  rotate_left
  · ipureintro; exact Hha
  iapply (bootOkK_of_partsF cfg U γ N _ _ sto bk bw bc bv γA cil d D i0 h Hvs hlog Hmem Hbc.2.2 Hbc.1
    Hbc.2.1 HbD Lk Ir)
  isplitl [«$r0»]
  · iexact «$r0»
  isplitl [Hs]
  · iexact Hs
  isplitl [Hbk]
  · iexact Hbk
  isplitl [Hbw]
  · iexact Hbw
  isplitl [Hc]
  · iexact Hc
  isplitl [Hr]
  · iexact Hr
  isplitr
  · iexact HprtOk
  isplitl [HwL]
  · rw [← Hbc.1]; iexact HwL
  isplitl [Harea]
  · rw [Hha]; iexact Harea
  isplitr
  · iexact Hss
  isplitl [Hraft]
  · iexact Hraft
  isplitl [Hvcn HclBe Hmem]
  · iunfold bootClusterDone
    iframe Hvcn HclBe Hmem Hcl Hrc Hrcd Hcid Hclg Hmembers
    try (ipureintro; exact Hclnn)
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRows
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hnew]
  · iexact Hnew
  isplitl [Hck]
  · iexact Hck
  iexact Hhalf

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
    {κ : Type} (F0 Fw Fsn Fx0 : IProp GF) (Fx : κ → IProp GF) (Fr Ft Fu Fv Fh : IProp GF) (Fh1 Fh2 : Loc → IProp GF)
    (hTD : bootFirstG.touchD.law cfg F0) (hTM : bootFirstG.touchM.law cfg F0 Fw Fsn)
    (hSS : bootFirstG.snap.law cfg Fsn Fx0 Fr)
    -- the WAL
    (a : WalA GF) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF)
    (hEx : bootFirstG.walExist.law cfg Fw Fx0 Fx Ft a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') Q1 Q2)
    -- a named blank WAL: `Unsaved` → `true`, the backend removed durably, the WAL discarded
    (Fe : IProp GF) (hUn : bootFirstG.unsaved.law cfg Ft Fu Fh Fe)
    -- WT-1 (`Unsaved` not `(true, nil)`): the `haveWAL` path, which ends in `Fatal`
    (hHB : bootFirstG.haveBackend.law cfg iprop(Fh ∨ Fe) Fh1) (hDW : bootFirstG.haveDirW.law cfg Fh1 Fh2)
    (hTorn : bootFirstG.haveTorn.law cfg Fh2)
    (hRm : bootFirstG.rmBackend.law cfg Fu Fv)
    (hDis : bootFirstG.discard.law cfg Fv Fx a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') Q1 Q2)
    -- the backend's open
    -- (#92 7563300177) indexed by `κ` (the data state the open finds: `removeBackendDurably`'s path reaches another one
    -- than `Exist`'s `false`), each index's pre-image a consequence of its input `Fx k`
    (mf : BModeF HasLC.hasLC GF) (D0 : κ → backend.Data)
    -- (#92 item 8) `Qs0` the open's frame once the backend's directory is synced (`bootstrapBackend`'s `!beExist`)
    (Qc0 Qo0 Qs0 : κ → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : κ → Prop)
    (Qk : κ → Fs.Ino → IProp GF)
    (hBEx : ∀ k, bootFirstG.backendExist.law cfg (Fx k) (D0 k) (xb k))
    (hPre : ∀ k, Fx k ⊢ ⌜bkImage.bkPreImage (D0 k)⌝)
    (hmd : ∀ i : Fs.Ino, (mf.at i).tagOf = some i)
    -- `bootstrap.spec`'s premises
    (Hnf : cfg.UnsafeNoFsync' = false) (Hidr : bootGo.idRaftOk cfg U) (Hune : bootGo.urlsNe U)
    (HU : bootGo.bootURLsPlain U) (Hfips : crypto.fips140.GodebugFips140Off)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (Hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken')
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        F0 ∗
        -- the backend open's wand and certificate law (`bootstrapBackend.spec`'s first-start arm) and the path law
        (∀ k, Fx k -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
          backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' (D0 k) (Qc0 k) (Qo0 k) P W Pk mf) ∗
        □ (∀ i0 : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (mf.at i0)) ∗
        -- (#92 item 8) the open's sync law, and the path law at the frame the open leaves (`bootQoS`)
        (∀ k, bootSyncLaw mf (Qo0 k) (Qs0 k)) ∗
        (∀ k (be : Bool) (i0 : Fs.Ino), bootPathLaw cfg (bootQoS be (Qo0 k) (Qs0 k)) i0 mf (Qk k i0)) ∗
        srvTermPos γ.cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        (∃ H : http.HttpNet GF, bootNetOk H cfg U) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (i0 : Fs.Ino) (h : WalH GF),
            bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
              (bootGo.dir U cfg.InitialClusterToken') b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ Q2 h ∗ (∃ k, Qk k i0) ∗ Fr }} := by
  iintro %Φ ⟨#Hpkg, %Hpure, #Hzlg, Hfg, Hvoff, #Hro, Hrauth, HF0, Hopen, #Hic, Hsync, #Hpl, #Htp, HLB, HIr, #Hnet⟩ HΦ
  iapply (bootstrap.wp_firstGSrc False (bootstrapCluster.specFreshSrcErr_of hC.hClus) hC cfg U U γ N Lk Ir F0 Fw Fsn Fx0 Fx Fr Ft Fu Fv Fh Fh1 Fh2 hTD hTM hSS a Q1 Q2 hEx Fe hUn hHB hDW hTorn hRm hDis mf D0 Qc0 Qo0 Qs0 xb Qk hBEx hPre hmd Hnf Hidr Hune (fun h => h Hpure.2.1.2.1) HU Hfips HiOk HiOk Hvs Hlog Hmem Hwd) $$ [Hfg Hvoff Hrauth HF0 Hopen Hsync HLB HIr]
  · iframe Hpkg Hzlg Hfg Hvoff Hro Hrauth HF0 Hopen Hic Hsync Hpl Htp HLB HIr Hnet
    isplitl []
    · ipureintro; exact ⟨Hpure.1, Hpure.2.1.new, Hpure.2.2⟩
    iapply bootSrc_own cfg U Hpure.2.1.2.1
  inext
  iintro %b %err ⟨-, Hb⟩
  iapply HΦ
  iexact Hb

end spec

end EtcdGrove
end Perennial
