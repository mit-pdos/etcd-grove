/- I-F, I-S. Touch and bootstrap the restart snapshot directory at the pinned WAL floor. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartMemOkSLinked

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSnapCore
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDataLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalkLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable (a : Inputs) (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- I-S. A store-held directory uses the explicit pin law in its
precondition. This call never opens a restart directory by itself. -/
theorem restart_held_snapshot :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ cfg H γs img rm, bootstrapSnapshot.specAt (GF := etcdDistGF) cfg (.held H γs img rm) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg H γs img rm hlen _
  try dsimp only
  iintro %Φ ⟨#Hpkg, #Hz, %hc, Hsd, Hab⟩ HΦ
  wp_apply (bootstrapSnapshot.wp_proofHeldArm config.ServerConfig.wp_SnapDir snap.wp_New zap.Logger.wp_Fatal
    zap.Logger.wp_Error zap.Logger.wp_Info zap.wp_String zap.wp_Error strings.wp_ToLower
    _root_.Perennial.strings.wp_HasPrefix _root_.Perennial.strings.wp_HasSuffix cfg H hc γs img rm hlen)
    $$ [Hsd Hab] as %ss ⟨#Hss, -, Hsd⟩
  · iframe Hab; iframe #
    iintro - Hnc; imodintro; iframe Hnc Hsd
  iapply HΦ
  iframe Hss Hsd

/-- I-S. Both directory cleanup operations at the pin used by the born store. -/
theorem restart_clean_pin :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ _ : backend.FsNoErrAll, snapSteps.cleanPinSpec (GF := etcdDistGF) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hnf
  letI : backend.FsNoErrAll := hnf
  exact snapSteps.cleanPinSpec_holds
    walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist
    walfs.filepath.wp_Clean
    walfs.filepath.wp_Dir
    walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_CheckDirPermission
    zap.wp_Error
    zap.Logger.wp_Warn
    (walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_syncDirErr errReadable)
    (walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_syncDirAboveRootErr errReadable)
    walfs.os.wp_StatAboveRoot
    walfs.filepath.wp_Join
    walfs.filepath.wp_Abs
    (walfs.os.File.wp_CloseErr errReadable)
    _root_.Perennial.sort.wp_Strings
    walfs.filepath.wp_Ext
    walfs.fmt.wp_ErrorfStrs
    zap.wp_String
    zap.Logger.wp_Error

/-- `restart_data_prefix` for any predicate of the error (p2-su-err). -/
theorem restart_data_prefixErr (E : GoInterface → IProp etcdDistGF) [hPE : ∀ e, Persistent (E e)] (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hT : fileutil.TouchDirAll.specErr E (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) (live : Bool := false) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let R := member c d bl i (pinInputs a)
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ (if live then iprop(runPermitB γf ∗ snapHB C L g ss) else snapHB C L g ss))
    ∃ M : GName → GName → IProp etcdDistGF,
      (∀ (γd γf : GName),
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
            R.CodeD (atCtx L) γd γf }}
          (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
            (Val #(path.joinModel [cfg.DataDir', go!"member"])))
        {{ (err : GoInterface), RET #err;
            (⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨ (⌜err = GoInterface.nil⌝ ∗ M γd γf) }}) ∧
      dataR.bootstrapSnapshot.spec cfg M S := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro C R S
  have hdd : C.dd = cfg.DataDir' := hc.1.symm
  let M := fun (γd γf : GName) => iprop(∃ g : DataGB,
    dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ runPermitB γf ∗ memberMadeB C L g)
  refine ⟨M, ?_, ?_⟩
  · intro γd γf
    letI : ∀ j, Timeless (codeLbStar c d i (pinInputs a) L γf j) := codeLbStar_timeless c d i a L γf
    have heq : R.CodeD (atCtx L) γd γf =
        CodeDBc C (image c d bl) sameImage L γd γf (codeLbStar c d i (pinInputs a) L γf) := rfl
    rw [heq]
    iintro %Φ ⟨#Hpkg, #Hz, Hcode⟩ HΦ
    iunfold CodeDBc at Hcode
    icases Hcode with ⟨%g, #Hs, #Hb, Hpermit, Hv, Hpv⟩
    wp_apply (dataBornTouchMember_wpErr E L (G := G) hT
      C (image c d bl) sameImage γd γf (codeLbStar c d i (pinInputs a) L γf) cfg hdd g) $$ [Hv] as %err Herr
    · try iframe Hpkg Hz
      try iframe #
      iexact Hv
    iapply HΦ
    icases Herr with (⟨%he, Hv, #Hm⟩ | ⟨%he, Hfe⟩)
    · iright; isplitr; · ipureintro; exact he
      unfold M
      iexists g; iframe Hs Hb Hv Hpv Hpermit Hm
    ileft; iframe Hfe; ipureintro; exact he
  · intro γd γf
    letI : ∀ j, Timeless (codeLbStar c d i (pinInputs a) L γf j) := codeLbStar_timeless c d i a L γf
    unfold M S
    iintro %Φ ⟨#Hpkg, #Hz, %g, #Hs, #Hb, Hv, Hpv, Hpermit, #Hm⟩ HΦ
    wp_apply (dataBornSnapshot_modes L (G := G) (wp_bootstrapSnapshotPre (hG := hG)).1
      (restart_held_snapshot L) (restart_clean_pin L) C (image c d bl) sameImage γd γf
      (codeLbStar c d i (pinInputs a) L γf) cfg hdd g) $$ [Hv] as %ss ⟨Hv, Hh⟩
    · try iframe Hpkg Hz
      try iframe #
      iexact Hv
    iapply HΦ
    iunfold snapHB at Hh
    icases Hh with ⟨%roots, %q, #Hp, Hq, #Hss⟩
    isplitr
    · rw [← hdd]; iexact Hss
    iexists g, ss
    iframe Hs Hb Hv Hpv
    cases live <;> simp only [↓reduceIte, Bool.false_eq_true]
    all_goals try iframe Hpermit
    all_goals iunfold snapHB
    all_goals iexists roots, q; iframe Hp Hq Hss

/-- I-F, I-S, I-W. The restart directory prefix. Keep the same store
and floor names across both calls, including when a prior attempt
left a snapshot directory. The backend gets the store, phase and provenance views and root
permission at the snapshotter returned by the second call, and (ledger "The restart's code handle carries
`bootClosed`") the data's closed stage. -/
theorem restart_data_prefix (hc : (member c d bl i (pinInputs a)).cfgOk cfg) (live : Bool := false) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let R := member c d bl i (pinInputs a)
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ (if live then iprop(runPermitB γf ∗ snapHB C L g ss) else snapHB C L g ss))
    ∃ M : GName → GName → IProp etcdDistGF,
      (∀ (γd γf : GName),
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
            R.CodeD (atCtx L) γd γf }}
          (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
            (Val #(path.joinModel [cfg.DataDir', go!"member"])))
        {{ (err : GoInterface), RET #err;
            (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ (⌜err = GoInterface.nil⌝ ∗ M γd γf) }}) ∧
      dataR.bootstrapSnapshot.spec cfg M S :=
  restart_data_prefixErr c d bl i a L cfg (fmtErrorOk (hG := ⟨G, atCtx L⟩)) hc (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) live

variable [π : NetProtoGS]

/-- I-F, I-S, I-B. At the member's restart contract the backend now
receives the actual output of the snapshot call. Neither prefix call
is required of the backend producer. -/
theorem restart_after_snapshot (a : Inputs) (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hBackend : ∀ (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName),
      letI : GooseLocalGS etcdDistGF := atCtx L
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      let R := member c d bl i (pinInputs a)
      let C := memberDataNU c d bl i
      let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
        dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
      -- (W06 C2, as `BornOps.bb`/`fresh_backend_fdb`) the generation's thread bound (`imgRestart.law`'s premise)
      -- and the receipt bound (`hb`, `Stage1.Ctx`'s at the caller): `bootstrapBackend`'s instances
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      receiptBound etcdDistGF ≤ etcdSteps →
      R.cfgOk cfg →
      dataR.bootstrapBackend.spec R (seamWI c d bl i L cfg) (seamDM c d bl i L) cfg { c.γ with reg := r } S true)
    (hInstall : bornInstall c d bl i) :
    imgRestart.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i := by
  apply restart_linked c d bl i a Hd hs _ (seams_memOkS c d bl i π hInstall)
  intro L cfg r
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  dsimp only
  intro ht hc
  obtain ⟨M, hM, hS⟩ := restart_data_prefix c d bl i a L cfg hc
  exact ⟨M, _, hM, hS, hBackend L cfg r ht hb hc⟩

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
