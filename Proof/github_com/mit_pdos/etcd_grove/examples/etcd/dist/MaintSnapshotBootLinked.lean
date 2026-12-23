/- Initialize both packages in the stable client, retaining the launch
filesystem and the registered Snapshot address for the backup program. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotAddrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotInitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotPkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExtsCrash
public import Proof.runtime.InitEmpty
public import Net.Statement.DistCrashAdequacy

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net
open github_com.mit_pdos.etcd_grove.examples.lib
open go_etcd_io.etcd.etcdutl.v3

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk

/-- Boot a stable Snapshot client. The body starts with the initialized
etcdutl package, the original thread token and all the files on disk. -/
theorem snapshotClientBoot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [etcdstart.Assumptions] [snapshot.Assumptions] [_root_.Perennial.errors.Assumptions]
    (c : ClusterNames) (a : GoString) (id : w64) (digest : List w8 → List w8)
    (e : Expr) (σ : state) (Hσ : ClientStart σ) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (Hrun : ∀ L : GooseLocalGS etcdDistGF,
      letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ∀ [ThreadBoundLe etcdDistGF (2 ^ 29)] [ReceiptBoundLe etcdDistGF (2 ^ 60)],
        (Fs.gooseOsGS (L := hG.goose_localGS)).env = (extLocal Fs.fsExt σ.world).env →
        isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
          threadTok ∗ Net.fsStartResG hG.goose_localGS (extLocal Fs.fsExt σ.world) ∗
          snapshotAddrAt (G := G) noFloor c a id digest ⊢ WP e {{ v, ⌜v = #()⌝ }}) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (SnapshotInit.initialize' #() ;; e) σ
      (snapshotAddrAt (G := G) noFloor c a id digest) := by
  intro hG hGG hL _ hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [hT]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hrb; omega⟩
  letI := etcdNetExtsCrashInterpD4b
  iintro Haddr Hls Hgs Htok
  imod Net.fsStartResG_of_localStart hG.goose_localGS σ.world Hσ $$ Hls with ⟨%hE, Hfs⟩
  imod prometheus.regKeys_alloc (GF := etcdDistGF) etcdstart.regQs SnapshotInit.regQsOk with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) etcdstart.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (SnapshotInit.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  wp_apply (SnapshotInit.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _
    SnapshotInit.getIsPkgInit_start SnapshotInit.getIsPkgInit_snap) $$ [Hown Hns] as ⟨-, -, #Hpkg⟩
  · iframe
  iapply Hrun hG.goose_localGS hE
  iframe Hpkg Htok Hfs Haddr

end Perennial.EtcdGrove.etcd_dist
