/- Lean-first (no Rocq counterpart).

**W06's WAL scan at the restart store** (I-W, I-S; T3-open lead 6, 2026-12-13; the coordinator's decision (b) on
`t3/post-w06be-1.md`; WAL lead 72): `recoverSnapshot`'s `wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())` at the
member's restart image, in the restart walk's form `walR.ValidSnapshotEntries.spec` (`restart/Ops.lean`), at `seamWI`
(`skel/RestartSeamsLinked.lean`), from the restart store's scan `walKeepR_vse_linked` (`real/WalKeepRVseLinked.lean`,
post `scanResultR`). Consumer: agy-1's restart `bootstrapBackend` at the born store (W06's `hBackend`, through
`W06VseLinked`'s `w06_vse`).

No premise. The torn arm reads the store's record from the scan's witness (`tornScanR_RP`: the handle's `storeRecR`,
WAL lead 72), the WAL's certificate from it (`tornScanRP_cert` at `tornPreCert_law_holds`), and converts it at the
walk's floor through the data store's registry, held in `sdAt` (`floorInvB_scanK` with the crash token, after the
scan's last step: `wp_ncfupd_post`). The result is `SDK srvSnapSd` at the walk's floor (the `SD` arm) or `snapSaved`
(the torn `Sv` arm).

Linking tier (it uses `walKeepR_vse_linked` and `seamWI`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRVseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalTornCert

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage SDK)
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

/-- `restart_wal_vseF` for any predicate of the error (p2-su-err). -/
theorem restart_wal_vseFErr (Er : GoInterface → IProp etcdDistGF) (a : Inputs) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (L : GooseLocalGS etcdDistGF) (hc : (member c d bl i a).cfgOk cfg)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS etcdDistGF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) walSrvMr) :
    walR.ValidSnapshotEntries.specErr Er (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg) cfg
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; snapSaved (memberDataNU c d bl i).γsd) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf m
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, seamWI]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  have hdir : cfg.DedicatedWALDir' = (memberWalLoc (memberNameD d i)).dir := hc.2
  iintro %Φ ⟨#Hpkg, #Hlg, ⟨-, #Hfl⟩, Hc, -⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  rw [hdir]
  iapply wp_ncfupd_post _ _ rfl
  wp_apply (walKeepR_vseErr Er hVSE (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L))
      (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (memberIdD d i) sd cfg.Logger' γw) $$ [Hc]
      as %sl %err ⟨Hc, Hr⟩
  · try iframe Hpkg
    try iframe Hlg
    iunfold walCodeR
    iexists n
    iexact Hc
  ihave Hcw : codeW c d bl i (atCtx L) γw γf $$ [Hc Hrest]
  · iunfold codeW
    try isimp only [memberClD, memberClOf]
    iframe Hrest
    iunfold walCodeR at Hc
    try isimp only [memberClD, memberClOf] at Hc
    iexact Hc
  iunfold scanResultRErr at Hr
  icases Hr with (He | ⟨%he, %ps, Hps, %l, #Hsn, Hrec, Hnw⟩)
  · iapply ncfupd_ret
    iapply HΦ
    isplitl [Hcw]
    · iexact Hcw
    ileft; iexact He
  icases Hnw with ⟨%s, %hs, Hsd⟩
  icases Hsd with (#Hsd | Ht)
  · iapply ncfupd_ret
    iapply HΦ
    isplitl [Hcw]
    · iexact Hcw
    iright
    isplitr
    · ipureintro; exact he
    iexists ps
    iframe Hps
    iexists l
    iframe Hsn Hrec
    iexists s
    isplitr
    · ipureintro; exact hs
    ileft
    iunfold realSD
    imodintro
    iexact Hsd
  icases tornScanR_lb γw l s _ _ $$ Ht with ⟨Ht, #Htl⟩
  iunfold tornScanR at Ht
  icases Ht with ⟨#Htr, Ht⟩
  ihave Htp := tornScanR_RP γw l s (memberClD c d bl).γ.cl (qfM c d bl i (atCtx L)) $$ [Ht]
  · iunfold tornScanR
    iframe Htr
    iExactEq Ht; rfl
  ihave Hcert := tornScanRP_cert tornPreCert_law_holds γw l s _ (qfM c d bl i (atCtx L)) hs $$ Htp
  iapply (ncfupd_wand (P := iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat s.1) ∨
    snapSaved (memberDataNU c d bl i).γsd s.1)))
  isplitl [Hcert]
  · icases Hcert with ⟨%γf', Hq⟩
    iunfold SDK at Hq
    icases Hq with (%h0 | ⟨%x, %hx, Hq⟩)
    · iapply ncfupd_ret
      ileft
      iunfold SDK
      ileft
      ipureintro; exact h0
    have hxs : x = s.1 := by word
    subst hxs
    iapply (floorInvB_scanK ⊤ CoPset.subseteq_top CoPset.subseteq_top (memberDataNU c d bl i).γr
      (memberDataNU c d bl i).γsd γd γf γf' s.1)
    iframe Hfl
    iunfold qfM at Hq
    iexact Hq
  iintro #Hor
  iapply HΦ
  isplitl [Hcw]
  · iexact Hcw
  iright
  isplitr
  · ipureintro; exact he
  iexists ps
  iframe Hps
  iexists l
  iframe Hsn Hrec
  iexists s
  isplitr
  · ipureintro; exact hs
  icases Hor with (#Hsd | #Hsv)
  · ileft
    iunfold realSD
    imodintro
    iexact Hsd
  iright
  isplitr
  · imodintro
    iexact Htl
  iright
  imodintro
  iexact Hsv

/-- (I-W, I-S) **W06's scan** (WAL lead 72; formerly at `restartScanRec.law` and `restartFloorBound.law`):
`walR.ValidSnapshotEntries.spec` at the member, with `Sv := snapSaved γsd`. The torn arm's certificate is converted
at the walk's floor `γf` by the data store's registry (`sdAt`'s `floorInvB`), so it is `SD` or `Sv`, never the
`≤ m` arm. -/
theorem restart_wal_vseF (a : Inputs) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (L : GooseLocalGS etcdDistGF) (hc : (member c d bl i a).cfgOk cfg) :
    walR.ValidSnapshotEntries.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg) cfg
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; snapSaved (memberDataNU c d bl i).γsd) :=
  restart_wal_vseFErr c d bl i errNe a cfg L hc
    (by intros; exact wal.ValidSnapshotEntries.specErr_errNe (hG := ⟨G, atCtx L⟩) (srvWalVSE_linked (hG := ⟨G, atCtx L⟩)))

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
