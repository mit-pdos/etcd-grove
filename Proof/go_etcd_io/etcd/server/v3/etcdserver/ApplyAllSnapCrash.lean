/-
Proof of `applyAll`'s snapshot case at a crash-mode (lent) member, `EtcdServer.applyAll.specSnapM (some L)`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__applyAll.lean`; M6b-6 follow-up, d4-hSC aasnap, 2026-12-11).
Lean-first (no Rocq counterpart).

Generated from `ApplyAllSnap.lean`'s `wp_proofSnapM` (the plain member's) by
`/shared/tmp/etcd-grove-d4/hsc/aasnap-gen/genaa.py`, with four changes: the image taken out of the data store's
snapshot directory by `dataLiveTake` (in place of `snapRmM_take`/`snapDir_take`), at the ticket's ceiling
`x0 ≤ max commit0 g < i`; the image's certificate at `srvImageOn` from the take's (`SrvLentAt`'s `imgC = srvImageM`);
the client's payload at the image `S.cl.KBc D D` from the ticket's OPEN row (`srvLiveTkS`); and
`applySnapshot.specSnapM (some L)` in place of the plain arm, its post `srvSnapAppliedCrash` rebuilt into
`srvSnapOwnL (some L)` (the ticket back at the new backend's inode and directory, `srvSnapROL_succ`).

Ported to `lean` on 2026-12-12 (Member/Start lead 4, from branch `d4-hsc-aasnap/2026-12-11` at `1a29868da0b`).
(data-r5 lead 13, 2026-12-13, ledger "the commit obligation in the ticket") Over the store's interface: the member
premise is `L.memOkS` (`SrvStore.lean`: a store `S` with `SrvLentAtS` and its commit obligation at the cluster), the take
is `S`'s `take.law`, and `applySnapshot`'s crash arm takes `S.Tkn` and `S.install.law`. The database's fsync `hnf` is
`srvSnapROL`'s conjunct (#92 (H), ledger 2026-12-11, E 7615873257).
-/
module

public import Spec.go_etcd_io.raft.v3.IsEmptySnap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetRaftTerm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapCrashDefs

@[expose] public section

-- Build speed: the unused-variables linter cost 1.1s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`applyAll.specSnapM` at a crash-mode (lent) member** (M6b-6 follow-up; see the file header): at the mode `some L`
whose member guarantee `L.Mem` gives the member's data store `S` over its interface (`L.memOkS`: `SrvLentAtS`, the
ticket `L.Tk` the store's beside the server's DataDir field, the removal facts and receipt the store's, the member's
snapshot location the store's directory, the store's image certificate the server's, the client's index reader the meta
index, the store's take and install laws; and its commit obligation at the cluster). The database's fsync (`hnf`) is the
bundle's (`srvSnapROL`, #92 (H)). -/
theorem EtcdServer.applyAll.wp_proofSnapCrash (links : ReadNames → Nat → GName → TLink GF) (L : SrvLent GF)
    -- (ledger "W02 selected member guarantee: the install obligation as a parameter") the store's install obligation
    -- `Inst`, only handed to the snapshot arm
    {Inst : SrvStore GF → Prop} (hLA : L.memOkSI Inst)
    {qo : Option Qp} {prsW : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF}
    -- (D1, ledger "Amendment D1 applyAll.specSnapM") `specSnapM`'s five, `applySnapshot.specSnapM`'s
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat} {RtC : Cluster → w64 → w64 → IProp GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    {be : Loc → apply.AEnv GF → GName → IProp GF} {Chan : ApplyNames → GName → apply.KChan GF}
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, passed through
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    (hASnap : EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) links qo prsW Inst CIPc HkS TMt tag0 RtC be Chan
      TMht)
    (hAE : EtcdServer.applyEntries.specNil (GF := GF) (hG := hG))
    (hBk : EtcdServer.Backend.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hV : backend.VerifyBackendConsistency.spec (GF := GF) (hG := hG))
    (hSINC : EtcdServer.snapshotIfNeededAndCompactRaftLog.specNoop (GF := GF) (hG := hG))
    -- the merge branch, as `wp_proofOn`'s
    (hGT : raftpb.Message.GetTerm.spec (GF := GF) (hG := hG))
    (hCM : EtcdServer.createMergedSnapshotMessage.specCaughtUp (GF := GF) (hG := hG))
    (hSMS : EtcdServer.sendMergedSnap.spec (GF := GF) (hG := hG))
    (hGTo : raftpb.Message.GetTo.spec (GF := GF) (hG := hG))
    (hRSn : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hImg : mvcc.api.mvccImage_snapshot.law (GF := GF) (hG := hG))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (hx : mvcc.api.mvccBackend_excl.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    -- (keepfix (c) step 1) the raft term's guard and `SetRaftTerm`
    (hIES : IsEmptySnap.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    -- (D1) the merged window's laws (`mergedCreate_window`'s) at the installed generation `TMt cl (some j)`: the CI
    -- predicate's projection to `srvCIP` (the commit's save), the freeze and observation laws at the lock's family
    (hCP : ∀ cl greg gdn k tm rt, CIPc cl greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H)
    (hFz : ∀ cl tag, tmFreezeLawH (GF := GF) (hG := hG) cl (TMt cl tag) (CIPc cl) (TMht cl tag) := by
      exact fun cl _ => tmFreezeLawH_of (tmFreezeLaw_default cl _ (fun _ _ _ _ _ => by iintro H; iexact H)))
    (hOb : ∀ cl tag, tmObsLaw (GF := GF) cl (TMt cl tag) := by exact fun cl _ => tmObsLaw_default cl)
    (row : SnapshotRow (GF := GF) := SnapshotRow.physical hPers hImg hj hx hSnap)
    (hbe : be = row.be := by rfl) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) links prsW qo CIPc HkS TMt tag0 RtC be Chan TMht := by
  subst be
  intro s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n
    sa ag r0 rtm hMem hcI hrtP hany hag hgi hi61 hboot hAL hcia hpg hpeers hr0bk hraft hc0 hch hlog0 hγn hnI hbase hns
  have hai : uint.Z ai < uint.Z sv.Metadata'.Index' := by omega
  -- (M6b-6) the member's data store `S` (`SrvLentAt`) and its certificate law
  obtain ⟨S, ⟨hEq, htake, hinst⟩, hic, hdfSlot⟩ := hLA s γr nid γn.commit0 hMem
  obtain ⟨hTk, hRm, hCb, hloc, hImgEq, hIM⟩ := hEq
  simp only [srvSnapOwnL.eq_2, srvSnapResL.eq_2, SrvLent.pathAt, SrvLent.offAt, hdfSlot,
    srvEpochOpen, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  cases hM : E.authMode with
  | any => exact absurd hM hany
  | offN γo =>
    -- (no-mode N3 m5a) no server runs with auth off
    wp_start as ⟨-, #Hsrv, -⟩
    iapply (isServerM_off s γ ci TM E ρ γr _ (by simp [hM, auth.AuthMode.isOn]) (links γr k0 ρ.lw) (prsW γr k0 γ.ph.ls)
      (CIPc γr.raft.raft.cl) HkS (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0)) $$ Hsrv
  | on γa =>
  have hon : E.authOn = true := by simp [apply.AEnv.authOn, hM, auth.AuthMode.isOn]
  rw [hon] at hch
  try simp only [srvApplyKVM_true, kvAppliedM_true]
  wp_start as ⟨Hrtm, #Hsrv, #Hsa, #Hnid, #Hes, #Hesl, #Hsnf, Hsnv, ⟨#Hcert, #Hsloc⟩, #Hncf, #Hnc2, Hnr0,
    #Hracf, #Hracc, #Hrtf, #HreplayField, #Hrt, #Hmerge, Hcursor, HbootField, Hai, Hat, Hcs, Hss, Hst, Hbe, Happ, Hlr, Hgr, Hrdk, Hbr, HKV, Hao, #Hlog,
    #HW, HWA, Hka, HRS, HAR, #Hkv, HwalT, Hso, #HmetaSnap, #Hraise, #HRtC⟩
  icases srvApRes_cfg_size s γr _ $$ HAR with ⟨HAR, %hsz20⟩
  ihave #Hsrv' := Hsrv
  iunfold isServerM at Hsrv'
  icases Hsrv' with ⟨%Hρrd, -, -, ⟨%fv, #Hfl⟩, #Hatm, -, #HrnS, -⟩
  iunfold srvFieldsAtM at Hfl
  icases Hfl with ⟨#Hlgf, #Hlgnn, -, -, -, %Henv0, -, -, -, -, -, -, -, -, -, #Hmid, -⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, ⟨%g, #Hg, #Hgs⟩, ⟨%bsl, #Hbsl⟩, -⟩
  ihave #Pbe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hatm' := Hatm
  iunfold srvAtomicsM at Hatm'
  icases Hatm' with ⟨#Hainv, -, #HkiM⟩
  ihave #Hkvi := srvKVInvsM_true s E γr $$ HkiM
  ihave #Hkvi2 := Hkvi
  iunfold srvKVInvs at Hkvi2
  icases Hkvi2 with ⟨#HkI0, -, #Hrli, -, -, %Hkvp, -, -, -⟩
  obtain ⟨⟨hw1, hw2, hw3, hw4⟩, -⟩ := Hkvp
  -- the applied auth state is the applied log's
  icases kvAppliedOn_sa γr A x sa $$ Hka with ⟨Hka, %hsa⟩
  subst hsa
  -- the snapshot path's resources: the bundle, the counter, the backend's own
  icases Hso with ⟨#Hro0, %HleaseRow, Hsres⟩
  ihave #Hro : srvSnapROL S.Rm s ci E γr $$ []
  · rw [← hRm]; iexact Hro0
  ihave #Hro' := Hro
  iunfold srvSnapROL at Hro'
  icases Hro' with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d,
    %Hp, #Hcflg, #Hcfzl, #Hcfdd, #Hcffg, #Hfg, #Hvoff, #Hcfq, #Hcfw, #Hssf, #Hssi, #Hhkf, #Hhk, #Hstp, #Hidm,
    #Hdinv, #Half, #Hauf, #Hlpf, #Hclf, #Hal, #HalOk, #HauOk, #HauR, #HauSK, #HlpOk, #HlpCfg, #HlpMt, #Hrc,
    #HclOk, #Hvc, #Hks, #HlpI, #HlpM, ⟨#Hkvaddr, #Hkvm⟩, #Hcfg, #Hclgz, -, #Hsws⟩
  obtain ⟨hkb, hdbo, hmm, hsl, hdirps, hsop, hbr, hci, hhk, hwf, hlim, hlp,
    halbi, hmbP, hRO, hrb, hdd, hnf⟩ := Hp
  -- (auth-lease S3a §5) the lessor's mode the KV names' (`Hmo`), any lease mode
  icases HlpM with ⟨%Hmo, #HlpM, #HgrantGuard⟩
  icombine Hnid Hidm gives %Hidn
  subst Hidn
  -- (2026-12-28) the member's snapshot directory, by raft's names (`rnSnapInv`)
  have hslw : γn.node.snapLoc nid = some γd := by rw [hγn]; exact hsl
  ihave %hnidw : ⌜nid = γn.id⌝ $$ []
  · iunfold srvMergeAttachment at Hmerge
    icases Hmerge with ⟨#Hmidn, -⟩
    icombine Hnid Hmidn gives %h
    ipureintro; exact h
  rw [hnidw] at hslw
  -- the snapshot saved in the member's directory
  ihave #Hcok := Hrli
  iunfold srvRaftLogInv at Hcok
  icases Hcok with ⟨-, #Hcok, -⟩
  iunfold srvClusterOk at Hcok
  icases Hcok with ⟨-, -, -, -, -, -, -, %Hsloc'⟩
  ihave #Hsaved : snapSaved γd sv.Metadata'.Index' $$ []
  · iunfold snapSaved
    letI := srvStor (GF := GF) γr.raft.raft
    iapply (nodeSnapLocal_elem γr.raft.raft.cl nid γd (by rw [Hsloc'.1]; exact hsl))
    iexact Hsloc
  -- (M6b-6) the backend's own resources at the mode: the ticket `L.Tk d.γB i0 J ag` at the current backend's names and inode `i0`
  icases Hsres with ⟨%i0, %J, %d0, %al0, %dd, %Hkb0, Hstopc, Hbo, #Hal0, #Hdd, Hpath, #HdfOff, #Hbf0, HTk0⟩
  obtain rfl := srvBkTie_inj d d0 (hkb.symm.trans Hkb0)
  icombine Half Hal0 gives %Hale
  subst Hale
  icombine Hcfdd Hdd gives %Hdde
  subst Hdde
  -- (the bundle's rows were unfolded before the mode's case split, which rewrote `E.authMode` in them)
  ihave Hbo : backend.bOpen d.γB (srvOpenQ E.authMode) $$ [Hbo]
  · rw [hM]; iexact Hbo
  -- (data-r5 lead 13) the ticket is the member's store's (`SrvLentAtEq`), beside the server's DataDir field at it
  ihave HTk : iprop(S.Tk d.γB i0 J ag ∗ srvCfgFieldAddr s go!"DataDir" ↦□ S.dd) $$ [HTk0]
  · rw [← hTk]; iexact HTk0
  icases HTk with ⟨HSTk, #HdS⟩
  -- the store's data directory is the configuration's
  icombine Hcfdd HdS gives %HddS
  have HddS' : S.dd = cfg.DataDir' := by first | exact HddS.symm | exact HddS
  -- the member's snapshot directory is the store's
  have hγd : γd = S.γsd := Option.some.inj (hsl.symm.trans hloc)
  subst hγd
  -- the image above the applied index and raft's restart commit (the live take's premises)
  have hag' : uint.nat ag < uint.nat sv.Metadata'.Index' := by word
  have hc0' : γn.commit0 < uint.nat sv.Metadata'.Index' := by omega
  -- the snapshot directory at the store's fields (`SrvLentAtEq`: the image certificate the server's)
  ihave #Hsdinv : rnSnapInv γn.node γn.id (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm $$ []
  · iunfold rnSnapInv
    isplitr
    · ipureintro; exact hslw
    rw [show S.img = srvImageM γr.raft.raft from funext fun j => funext fun Dj => hImgEq j Dj]; iexact Hdinv
  -- the image's file out of the store's directory, lent (`SrvStore.take.law`: the ticket in flight, the image's
  -- certificate, code's half of the source's claim)
  wp_auto_lc 2
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  have ht := htake d.γB i0 J ag sv.Metadata'.Index' hag' hc0'
  rw [HddS'] at ht
  imod ht $$ Hlc1 Hlc2 HSTk Hsaved Hpath Hnc
    with ⟨Hnc, Hpath, %D, %js, %isrc, HLT, #HimgD, HSheld⟩
  imodintro
  iframe Hnc
  -- the image's certificate in the mode `on` (`SrvLentAtEq`'s `img = srvImageM`)
  ihave #Himg : srvImageOn γr.raft.raft sv.Metadata'.Index' D $$ []
  · rw [← srvImageM_on, ← hImgEq]; iexact HimgD
  -- the image's facts (`snapRecv_imageOn`): its committed log `A'` extending `A`
  have hai0 : uint.Z ag = uint.Z γr.raft.ai0 + A.length := by
    rw [hraft]; have := hAL; word
  imod snapRecv_imageOnR γr.raft.raft γr E sv.Metadata'.Index' ag D d A x cl _ _ hkb hraft hc0 hch
      hlog0 hai0 hgi hboot hRO r0 k0 hpeers $$ Hkvi Himg Hka HRS Hrc
    with ⟨Hka, HRS, %A', %u, #HA', %hcatch, %_hrestImg, %Hif, %Hpeer, %Hvot, #Him0, #HCp0⟩
  -- the applied log's model and compaction revision (`kvAppliedOn`'s, N3 m3a-ii)
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨HkaL0, %Hch0⟩
  iunfold kvAppliedLOn at HkaL0
  icases HkaL0 with ⟨#HA0, Hhi0, #Hc0, %He0⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A x (kvAuth γr.kv A)
      (kvLeases γr.kv A) $$ [Hhi0]
  · iunfold kvAppliedOn; iunfold kvAppliedLOn; iframe HA0 Hhi0 Hc0
    ipureintro; exact ⟨He0, Hch0⟩
  have HxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A := by
    refine ⟨?_, Hch0.2⟩
    unfold kvModel; rw [← He0]
  -- the KV's ghost state jumps to the image's log
  imod snapRecv_kv_jumpOn E γr A A' x _ Hif.pre (by have := Hif.hst.2; omega) $$ Hkvi Hka HA'
    with ⟨%Hnso, HkaL⟩
  obtain ⟨tI, hmeta⟩ := Hif.hmetaI
  -- (keepfix (c) step 1, #50) the image's stored pair committed (its certificate's term row)
  ihave #HcpI : srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI $$ []
  · ihave #HimgU := Himg
    first | iunfold srvImage at HimgU | iunfold srvImageOn at HimgU
    icases HimgU with ⟨-, (%h0 | #Hp)⟩
    · exfalso; rw [h0] at hai; word
    · have hmt : metaTermOf D = tI := metaTermOf_of_metaIs hmeta
      rw [← hmt]; iexact Hp
  -- the auth store's `Recover` facts at the image's log
  ihave #HauS : snapAuthResM E.authMode s ast E.RD γr A' $$ []
  · iapply snapAuthResM_on s ast E γr A' γa hM; iframe Hauf HauSK
  -- the apply thread's membership resources: the transport, the members' directory
  iunfold srvApRes at HAR
  icases HAR with ⟨%bh, %ix, %lgh', %tl, %lid, %cl', %lgc, %cid, %prs, #Hbhf, #Hbh, #Htrf, #Hmidf,
    #Hclf', #Hlgcf, #Hlgcnn, #Hcidf, Hmr, %Hpc, #Hdl⟩
  icombine Hclf Hclf' gives %Hcle
  subst Hcle
  icombine Hidm Hmidf gives %Hlide
  subst Hlide
  iunfold ccMembRes at Hmr
  icases Hmr with ⟨#Hrc', %γN, %c, %ps0, %Hcl, ⟨Htlive, Hback⟩, -, %Hdk0⟩
  -- (k0, ledger 2026-12-12, (a′)) the apply thread's members (at `k0`) are boot members at the boot members' peer URLs,
  -- the boot members raft's configuration (`restModelAt_bootUrls_inv`); the image's members' peer URLs are the boot
  -- members' (`Hpeer`)
  imod restModelAt_bootUrls_inv γr k0 A (by rw [hc0, hraft]; simp) $$ Hrli HA0 with %HbU
  obtain ⟨-, HbC, HbSz⟩ := HbU
  -- (2026-12-12, restartwalk; ledger d8152dcf9a) the image's members are the boot members at their peer URLs, each
  -- under its id (`restModel_memIdOk'`): their ascending ids `ps'` are the directory's, whatever the applied log `A`
  -- (until then from the applied members' ids, the directory's only once `A` holds the boot log)
  obtain ⟨ps', hmdI, hiffI, hdkI⟩ := ccDirOk_image Hdk0 HbC
    (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem Hpeer (restModel_memIdOk' _ _ _)
  -- (k0, (a′)) `Recover`'s premises at the lock's `U`: the image's members' peer URLs the boot members', at most `2^62`
  have hurlI : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot))
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem := by
    intro k mm hk
    have e := Hpeer k
    rw [hk] at e
    exact e.symm
  have hmszI : GMap.size (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem ≤ 2 ^ 62 :=
    HbSz _ (fun k h => by
      have e := congrArg Option.isSome (Hpeer k)
      simp only [Option.isSome_map] at e
      rw [← e]; exact h)
  ihave #HmdI : iprop(⌜membersDirOk (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem ps'
      γN.dir⌝ : IProp GF) $$ []
  · ipureintro; exact hmdI
  -- the snapshot state's indices
  iunfold srvSnapState at Hss
  icases Hss with ⟨%sd0, %sm0, %sf0, Hsd0, Hsm0, Hsf0, %Hdm0, #Hmst, #Hslb0⟩
  -- the configuration, rebuilt over `isServerApplyAll`'s two fields
  ihave #Hsa' := Hsa
  iunfold isServerApplyAll at Hsa'
  icases Hsa' with ⟨%wt, %msc, %sc, #Hwtf, #Hwt, #Hmscf, ⟨%γm, %Hγm, #Hmidm, -, #Hrnf, #Hrnsi⟩, #Hscf,
    ⟨%stg, #Hstgf, #Hstgc⟩, ⟨%scu, #Hscuf, -⟩, #Hinf, -,
    ⟨%tr, %γNt, %lidt, %SN, %TSN, #Htrf2, #Htr, %HγNt⟩, -, %Hkv0⟩
  ihave #Hcfg' := Hcfg $$ %sc %scu Hscf Hscuf
  -- `s.applySnapshot(ep, apply)`, in the mode `on`
  iunfold srvGoRes at Hgr
  icases Hgr with ⟨HgrW, HthT⟩
  have hposS : 0 < uint.Z sv.Metadata'.Index' := by have := hai; word
  imod snap_csIdCount γr.raft sv hposS hi61 hsz20 hboot $$ Hrli Hcert with %hcsz
  have hS := hASnap hrb s ep ap sn sv γ ci TM E ρ γr k0 ai at0 sd0 nc
      { cfg with SnapshotCount' := sc, SnapshotCatchUpEntries' := scu } ss hk hai hcsz d D lgh hkb
      hdbo hsop ⟨hwf, hlim, hci, hhk⟩ hmm hdd tI hmeta st b (by omega) (by omega)
      al ast lp cl x A r0 hRO A' u HxA Hif.hst
      (by first | exact Hif.nolease | (unfold snapImageLeasesOk; rw [hon]; exact Hif.nolease)) hbr hlp γp stp S
      i0 J hIM HddS' hCb hic hinst hnf ⟨Hif.halarm, Hnso⟩
      halbi hmbP Hif.hmemb _ Hif.himg hurlI hmszI Hvot (snapImage_clusterVerIn Hif hcatch hr0bk) γN tl c prs γN.dir ps' _ rfl Hdk0.net hiffI Hcl.1 sm0 cs
      cfg.ServerFeatureGate' cfg.QuotaBackendBytes' cfg.WarningApplyDuration'
      Hif.pre (by
        have h0 : γr.raft.ai0 = W64 0 := by rw [hraft]
        have := Hif.len; rw [h0, show uint.Z (W64 0) = 0 from rfl]; omega)
      ⟨by rw [Hif.hclaim.1, srvClaimM_pre_nil _ _ (by rw [hraft])], Hif.hclaim.2⟩
      (by first | exact Hif.hA' | (rw [hon]; exact Hif.hA')) hcatch (by first | exact Hif.hlease | (rw [hon]; exact Hif.hlease)) (by rw [hraft]) (by rw [hraft]) Hmo hany
      (by rw [hM]; exact ⟨⟨halbi.2.1, halbi.2.2.1, halbi.2.2.2⟩, Hif.hauthI,
        by have := Hif.len; omega⟩)
      γnc γn q hns (rtMax rtm rt) hrtP
  -- (keepfix (c) step 1) `!raft.IsEmptySnap(apply.snapshot)`: `s.consistIndex.SetRaftTerm(apply.raftTerm)`
  ihave #HsrvG := Hsrv
  iunfold isServerM at HsrvG
  icases HsrvG with ⟨-, #HsciG, -, -⟩
  iunfold isServerCI at HsciG
  icases HsciG with ⟨#HcifG, #HisCIG, -, -⟩
  ihave #HrpkgG : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #HcipkgG : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_apply hIES sn DFrac.discard (some sv) $$ [Hsnv] as %bE ⟨%HbE, Hsnv⟩
  · simp only [snapOpt]; iexact Hsnv
  simp only [Option.elim] at HbE
  subst HbE
  ihave Hsnv : ownSnapM sn DFrac.discard sv $$ [Hsnv]
  · first | iexact Hsnv | (iunfold snapOpt at Hsnv; iexact Hsnv)
  have hneS : sv.Metadata'.Index' ≠ W64 0 := by intro h; rw [h] at hai; word
  simp only [hneS, decide_false]
  (try wp_auto)
  -- (D1) at `CIPc`, through the raise kit (`specBatch`'s)
  wp_apply (wp_ci_setRaftTermP hSRT γ ci (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm rt n) $$ [Hrtm] as Hrtm
  · iframe Hrtm; iframe #
  (try wp_auto)
  try rw [hon] at hS
  simp only [srvApplyKVM_true] at hS
  -- (recover-proof, 2026-12-04) the cluster id, read-only (`srvApRes`'s): `Recover`'s
  ihave #Hcidc : ∃ cid : w64, membership.clusterCid (GF := GF) cl cid $$ []
  · iexists cid; iunfold membership.clusterCid; iexact Hcidf
  -- (#90 pg57 (3)) the lessor's minimum TTL, the cluster's (`srvSnapRO`'s at `E.mt`, `srvLpFix`)
  have hmtE : E.mt = ρ.kv.lt.mt := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := Henv0; exact srvLpFix.mt h
  clear htake hinst ht
  ihave #HlpMt' : lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt $$ []
  · rw [← hmtE]; iexact HlpMt
  wp_apply hS
    $$ [Hrtm Hsnv Hnr0 Hai Hat Hsd0 Hlr Hbr HLT HSheld Hpath Hst Hbe HKV HRS Htlive Hsm0 Hcs HbootField Hstopc
      Hbo HthT HwalT]
    as ⟨Hrtm, Hsapp, Hnr1, HthT, HbootField, HwalT⟩
  · iframe #; iframe
    -- (D1) `applySnapshot.specSnapM`'s raft-term certificate, `True` at the default
    try itrivial
  (try wp_auto)
  ihave Hgr : srvGoRes s $$ [HgrW HthT]
  · iunfold srvGoRes; iframe HgrW HthT
  iunfold srvSnapAppliedCrash at Hsapp
  icases Hsapp with ⟨%γ', %TM', %E', %b', %st', %d', %x', %cs', %Lp, %is, %J', %Hsa1, #Hsrv1, Hai, Hat, Hsd,
    Hsm, Hcs, #Hcso, Hst, Hbe, Hlr, Hbr, HKV, HRS, Hstopc, Hbo, Hpath, #Hbf', HLtk, Htlive,
    ⟨%kv', #Hkvf', #Hkvi', %Hkve⟩⟩
  obtain ⟨hbs, hkb', hP', hRO', hlo', hci', hxl, hxcr, hxch, hL, hbb'⟩ := Hsa1
  -- the apply thread's reader token, at the new environment's store (`beSucc` keeps it)
  ihave Hrdk : mvcc.api.mvccReaders (GF := GF) E'.γ 1 $$ [Hrdk]
  · iapply (show mvcc.api.mvccReaders (GF := GF) E.γ 1 ⊢ mvcc.api.mvccReaders E'.γ 1 by
      obtain ⟨-, _, _, _, _, _, _, _, _, _, _, hE⟩ := hbs; rw [hE]; exact .rfl)
    iexact Hrdk
  have hM' : E'.authMode = auth.AuthMode.on γa := by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, hE⟩ := hbs; rw [hE]; exact hM
  ihave HKV : srvApplyKVOn s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ [HKV]
  · rw [← srvApplyKVM_true (Ch := Chan γ' ρ.lw)]; iexact HKV
  -- `s.applyEntries(ep, apply)`: no entries
  wp_apply hAE s ep ap es $$ []
  · iframe #
  (try wp_auto)
  -- `backend.VerifyBackendConsistency(s.Backend(), s.Logger(), true, schema.AllBuckets...)`
  wp_apply hBk s E.γbe E.γlv none $$ [Hbr] as %be ⟨Hbr, -, %dB, -, #HbRO⟩
  · iframe #; iframe Hbr
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, the backend's
  ihave #Hvoff := srvBeRO_etcdVerifyOff dB $$ HbRO
  wp_apply hLg s fv.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply hV be fv.lg true bsl $$ []
  · iframe #
  (try wp_auto)
  -- `proposalsApplied.Set(float64(ep.appliedi))`
  iunfold gaugeSetSpec at Hgs
  wp_apply Hgs
  (try wp_auto)
  -- `s.applyWait.Trigger(ep.appliedi)`: the applied index jumps to the snapshot's, the auth state
  -- after the image's log published (`applied_jumpM`)
  ihave #Hsrv1' := Hsrv1
  iunfold isServerM at Hsrv1'
  icases Hsrv1' with ⟨-, -, -, -, #Hatm1, -, -⟩
  iunfold srvAtomicsM at Hatm1
  icases Hatm1 with ⟨#Hainv1, -, #HkiM1⟩
  ihave #Hkvi1 := srvKVInvsM_true s E' γr $$ HkiM1
  imod srvApplyKVOn_writer hPers hReach s E' γr ρ.wait x' _ (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ Hkvi1 HKV
    with ⟨HKV, #Hic, -, -, -⟩
  have hiL : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length := by
    rw [hraft]; have := Hif.len; word
  have hxm : x'.log = kvModel γr.kv A' := by rw [hxl] <;> rfl
  ihave #HkL : kvLogAtM γr sv.Metadata'.Index' x'.log $$ []
  · iunfold kvLogAtM; iexists A'; iframe HA'; ipureintro; exact ⟨hiL, hxm⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A' x' (kvAuth γr.kv A')
      (kvLeases γr.kv A')
    $$ [HkaL]
  · iunfold kvAppliedOn
    isplitl
    · rw [hxm]; iexact HkaL
    ipureintro; exact ⟨by first | exact hxch.trans (kvChainAt_alarmChain γr.kv A' hch).symm | (rw [hxch, hon, kvChainAt_alarmChain γr.kv A' hch]; done) | rw [hxch, kvChainAt_alarmChain γr.kv A' hch], hxcr⟩
  imod srvApplyKVOn_appliedPub hPers s E' ρ.wait x' _ γa hM' γr A' sv.Metadata'.Index' hiL (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ Hkvi1 HKV Hka
    with ⟨HKV, Hka, #Hpub⟩
  -- (#90 S7b, pg35) T3′'s floor at the image's index: the apply thread's `¼` of `γcl` lent by `srvRestM_floor`
  icases srvRestM_floor E' γr A' sv.Metadata'.Index' hiL $$ [HRS HA'] with ⟨Hcq, #Hnf, HRSw⟩
  · iframe HRS HA'
  imod applied_jumpM s E' γr ag sv.Metadata'.Index' x.log x'.log hgi
      (by rw [hxm, HxA.1]; exact kvModelOn_prefix γr.kv Hif.pre) _
    $$ Hainv1 Hao Hlog HkL Hic Hpub Hcq Hnf with ⟨Hao, #Hlb, #Hlog1, Hcq⟩
  ihave HRS := HRSw $$ Hcq
  iunfold isWaitTime at Hwt
  icases Hwt with ⟨%wi, %Hwi, -, #HTrig⟩
  subst Hwi
  wp_apply HTrig $$ []
  · iintro !>; iexact Hlb
  (try wp_auto)
  -- `<-apply.notifyc`: the payload's second receive
  wp_apply wp_notify2_receive2 γnc nc _ _ $$ [Hnr1] as ⟨Hnr2, -⟩
  · iframe Hnc2 Hnr1
  (try wp_auto)
  -- the post's facts: the voters, the log's last term, the membership resource at `A'`, the
  -- snapshot path's resources at the new backend
  have hpos : 0 < uint.Z sv.Metadata'.Index' := by have := hai; word
  have hρr : ρ.raft = γr.raft := by rw [← Hρrd]
  ihave #Hdl' := Hdl
  iunfold srvDynLog at Hdl'
  icases Hdl' with %Hlid
  imod epCsVoters_of_snap γr.raft sv cs' nid hpos hi61 Hlid hboot $$ Hrli Hcert Hcso with #Hcv
  ihave %hltA := lastTermIs_of_snap γr.raft sv A' hpos hi61 (by rw [hraft]) Hif.len $$ Hrli Hcert HA'
  have hlenP : (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' := by
    rw [hraft]; simp only [List.nil_append]
    have := Hif.len; have := uint_nat_eq sv.Metadata'.Index'; omega
  -- (I-N; member-start lead 15) the snapshot past the boot log: the applied members at `A'` are the voters
  ihave Hecs0 := epCsAt_of_voters_inv ρ.raft γn.k0 A' cs' ⊤ (by simp) (by
      rw [hρr, hlenP]; have := hboot; have := uint_nat_eq sv.Metadata'.Index'; omega) $$ [Hrli HA' Hcv]
  · rw [hρr]; iframe Hrli HA' Hcv
  imod Hecs0 with #Hecs
  -- (2026-12-12, restartwalk) the members at `A'` the image's (`hcatch`), the boot members (`Hpeer`)
  have hmo : srvMemOk γr.raft γr.kv.c0 k0 A' := by
    have hks : ∀ k, ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A')).mem !! k).isSome =
        ((memBoot γr.raft.raft.boot) !! k).isSome := fun k => by
      rw [hcatch]
      have := congrArg Option.isSome (Hpeer k)
      simpa only [Option.isSome_map] using this
    refine ⟨fun k hk => HbC k (by rw [← hks]; exact hk), Hpc.2.2.1, fun _ k hk => ?_⟩
    rw [hks]; exact Hdk0.boot k (Hdk0.cfg k hk)
  have hcov : srvPeersCover γr.raft γr.kv.c0 nid k0 A' Lp := srvPeersCover_of_cfg _ _ _ _ _ _ hmo fun f hf hne =>
    hL f ((netRh_member γN f).2 (Hdk0.cfg f hf)) hne
  ihave HAR' : srvApRes s γr k0 A' $$ [Htlive Hback]
  · iunfold srvApRes
    iexists bh, ix, lgh', tl, nid, cl, lgc, cid, Lp
    iframe Hbhf Hbh Htrf Hmidf Hclf' Hlgcf Hcidf Hdl
    isplitr
    · iexact Hlgcnn
    isplitl [Htlive Hback]
    · iunfold ccMembRes
      iframe Hrc'
      iexists γN, c, ps'
      iframe Htlive Hback
      ipureintro; rw [hcatch]; exact ⟨Hcl, hmdI, hdkI k0 A'⟩
    ipureintro; exact ⟨hcov, hmo⟩
  ihave #HsaSite := Hsrv1
  iunfold isServerM at HsaSite
  icases HsaSite with ⟨-, -, -, -, -, -, -, -, -, #HnewSite⟩
  ihave #HnewReg := srvLeaseSite_revokeReg s E' d' hkb' $$ HnewSite
  ihave #Hro1 := srvSnapROL_succ L.Rm s ci γr d d' al ast lp cl hbs hkb hkb' hP'
    hRO' $$ [HnewReg Hro0 Half Hauf Hlpf Hclf]
  · iframe HnewReg Hro0 Half Hauf Hlpf Hclf
  -- the snapshot path's resources at the mode, the ticket back at the new backend's inode `is` and directory `J'`
  ihave #HdfOff' : srvDfOff (GF := GF) E'.γbe $$ []
  · rw [beSucc_γbe hbs]; iexact HdfOff
  ihave Hso' : srvSnapROL L.Rm s ci E' γr ∗ ⌜γr.kv.lm = .revocable → L.rowOk E'.lpRow γr⌝ ∗
      (∃ (i J : Fs.Ino) (d : mvcc.KBReal) (al : Loc) (dd : GoString),
      ⌜E'.BkTie = srvBkTie d⌝ ∗
      srvStopChansM (some i) γr.raft.raft.cl γ' d (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
        (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
      backend.bOpen d.γB (srvOpenQ E'.authMode) ∗
      srvAlarmStoreAddr s ↦□ al ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ backend.bPathQ d.γB.db (config.backendPathOf dd) srvRowShare J ∗
      srvDfOff E'.γbe ∗ backend.bFile d.γB (config.backendPathOf dd) ∗ L.Tk d.γB i J sv.Metadata'.Index') $$ [Hstopc Hbo Hpath HLtk]
  · iframe Hro1
    isplitr
    · ipureintro
      obtain ⟨-, _, _, _, _, _, _, _, _, _, _, hE⟩ := hbs
      rw [hE]; exact HleaseRow
    iexists is, J', d', al, cfg.DataDir'
    iframe Hstopc Hbo Half Hcfdd Hpath HdfOff' Hbf'
    isplitr
    · ipureintro; exact hkb'
    rw [hTk, HddS']
    iframe Hcfdd HLtk
  iunfold epConfState at Hcs
  icases Hcs with ⟨Hcs, #Hcsok⟩
  -- the step's end, shared by the selects' branches: the apply thread at a state `stF` of the
  -- same consistent index
  ihave Hfin : iprop(∀ stF : ApplyState, ⌜loopOkL γ' stF sv.Metadata'.Index' ∧
        ciEff γ' stF.k = sv.Metadata'.Index'⌝ -∗
      epAppliedIAddr ep ↦ sv.Metadata'.Index' -∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' -∗
      epConfStateAddr ep ↦ cs' -∗ srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) -∗
      applyThreadOpt γ' qo stF -∗ applyBackend γ' ci b' -∗ ciApplying ci a t -∗ srvLgReader s -∗
      srvGoRes s -∗ mvcc.api.mvccReaders E'.γ 1 -∗
      srvApplyKVOn s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (row.be s E' ρ.lw) (Chan γ' ρ.lw) -∗
      kvAppliedOn γr.raft γr.kv A' x' (kvAuth γr.kv A')
      (kvLeases γr.kv A') -∗
      srvRestM E' γr k0 A' -∗ monoNatAuthOwn γr.cursor 1 n -∗ epReplayConfAddr ep ↦ (null : Loc) -∗ srvAppliedOwn γr sv.Metadata'.Index' -∗ Φ #()) $$ [HΦ Hbr HAR' HWA HwalT Hso' Hrtm]
  · iintro %stF %HF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
    ihave Hcs : epConfState ep cs' $$ [Hcs]
    · iunfold epConfState; iframe Hcs Hcsok
    ihave Hrtm : ciRaftTerm γ'.ci (rtMax rtm rt) $$ [Hrtm]
    · rw [hbs.1]; iexact Hrtm
    iapply HΦ
    iexists γ', TM', E', b', stF, A', cs'
    iframe Hrtm Hcursor HbootField
    isplitr
    · ipureintro; exact hbs
    iframe Hsrv1 HAR' HA' Hai Hat Hcs Hecs Hss Hst Hbe Happ Hlr Hgr Hrdk Hbr Hao Hlb HWA HwalT Hso'
    isplitr
    · ipureintro; rw [hbb']; exact srvBeTie_mk d' hkb'
    isplitl [HKV Hka HRS]
    · iexists x'; iframe HKV Hlog1 Hka HRS
    isplitr
    · iexists kv'; iframe Hkvf' Hkvi'; ipureintro; exact Hkve
    ipureintro; exact ⟨HF.1, HF.2, Hif.pre, hlenP, hltA⟩
  -- `select { case <-apply.raftAdvancedC: case <-s.stopping: return }`
  iunfold rnAdvChan at Hracc
  icases Hracc with ⟨%γac, #Hracc⟩
  ihave #HstgS := Hstgc
  iunfold stopChan at Hstgc
  icases Hstgc with ⟨%γsg, #Hstgc⟩
  wp_apply_core chan.wp_select_blocking_nil
  iapply BigAndL.bigAndL_cons.2
  isplit
  rotate_left
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stg, γsg
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownStopChan_is_chan $$ Hstgc
      iapply stop_chan_receive _ _ _ _ _ $$ Hstgc
      iintro ⟨-, -⟩
      (try wp_auto)
      ihave Hss : srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) $$ [Hsd Hsm Hsf0]
      · iunfold srvSnapState; iexists _, _, _; iframe Hsd Hsm Hsf0 Hmst Hslb0
        ipureintro; constructor <;> word
      have hF : loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' :=
        ⟨hlo', hci'⟩
      iapply Hfin $$ %st' %hF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
    iapply BigAndL.bigAndL_nil.2
    itrivial
  ileft
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, rac, γac
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownStopChan_is_chan $$ Hracc
  iapply stop_chan_receive _ _ _ _ _ $$ Hracc
  iintro ⟨-, -⟩
  (try wp_auto)
  -- `s.snapshotIfNeededAndCompactRaftLog(ep)`: nothing to do at the snapshot's index
  ihave Hfs : srvFS s $$ [Hsf0]
  · iunfold srvFS; iexists _; iexact Hsf0
  wp_apply hSINC s γr ep sv.Metadata'.Index' (by word) $$ [Hfs Hai Hsd Hsm]
    as ⟨Hfs, Hai, Hsd, Hsm⟩
  · iframe #; iframe
  (try wp_auto)
  iunfold srvFS at Hfs
  icases Hfs with ⟨%sf1, Hsf1⟩
  ihave Hss : srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) $$ [Hsd Hsm Hsf1]
  · iunfold srvSnapState; iexists _, _, _; iframe Hsd Hsm Hsf1 Hmst Hslb0
    ipureintro; constructor <;> word
  -- `select { case m := <-s.r.msgSnapC: ...; default: }`, as `wp_proofOn`'s at the snapshot's index
  have hF : loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' := ⟨hlo', hci'⟩
  have hlenZ : uint.Z sv.Metadata'.Index' = (A'.length : Int) := Hif.len
  iunfold srvMergeAttachment at Hmerge
  icases Hmerge with ⟨-, %srcChan, %pin, #Hcf, #Hmscb, #Hlocpin, #Htagpin⟩
  icombine Hmscf Hcf gives %hchan
  subst srcChan
  iunfold isRNMsgSnapC at Hmscb
  icases Hmscb with ⟨%γc, #Hmscb⟩
  ihave #Hmscch := is_bag_is_chan γc msc _ $$ Hmscb
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, msc, γc
      isplitr
      · ipureintro; rfl
      isplitr
      · iexact Hmscch
      unfold nonblockingRecvAu
      isplit
      · iapply chanBag_nbRecv γc msc _ _ $$ Hmscb
        iintro %m HP
        iunfold rnSnapMsg at HP
        icases HP with ⟨%sm, Hm, %Hty, #Hsm, -, #Huf, #Hsrc⟩
        ihave %Hsh := (letI := srvStor (GF := GF) γn.node; sentMsg_shape γn.node.cl srvClusterN γn.id sm) $$ Hsm
        obtain ⟨sn, hsn, -⟩ := Hsh.2 Hty
        ihave Hidx := srv_merge_index γn γr pin ⟨m, sm⟩ sn rt n Hty hsn hbase
          $$ Hsrc Hrt Hsm Hlocpin Htagpin
        rw [hγn]
        letI := srvStor (GF := GF) γr.raft.raft
        ihave %Hsnp := srv_sentSnap_pos γr γn.id sm sn Hty hsn $$ [Hrli Hsm]
        · iframe Hrli Hsm
        -- two Go steps' time receipts (`m`'s zero value, `GetTerm`'s method value), for the merge
        -- window's write tokens
        repeat (
          fail_if_success wp_bind (App (Val (GoInstruction _)) (Val _))
          wp_pure)
        wp_bind (App (Val (GoInstruction _)) (Val _))
        iapply wp_go_step_receipt'
        case hv => first | rfl | simp [val.isPanic]
        inext
        iintro Hr1 Hl1
        iapply wp_value'
        repeat (
          fail_if_success wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
          first | wp_pure | wp_load | wp_store | wp_alloc_auto)
        wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
        iapply wp_go_step_receipt'
        case hv => first | rfl | simp [val.isPanic]
        inext
        iintro Hr2 Hl2
        iapply wp_value'
        (try wp_auto)
        wp_apply (hGT.1 m (DFrac.own 1) DFrac.discard false sm) $$ [Hm] as Hm
        · iframe #; iframe Hm
        (try wp_auto)
        wp_if_destruct
        · -- The message belongs to the term of this apply batch.
          ihave ⟨Hcursor, %hidxRaft⟩ := Hidx $$ %(by clear hFz hOb hCP; first | assumption | (symm; assumption) | trivial) Hcursor
          (try wp_auto)
          -- Installing this snapshot already established the backend index at the apply cursor.
          ihave #HW' : srvWTPool E' γp $$ []
          · obtain ⟨-, p, P, f, cc, RO, RW, γl, γk, γo, PB, hE⟩ := hbs
            rw [hE]
            iunfold srvWTPool at HW
            unfold srvWTPool
            rw [show (E.onBe p P f cc RO RW γl γk γo PB).γbe = E.γbe from rfl]
            iexact HW
          icases srvApplyKVOn_coreA s E' ρ.wait x' _ (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ HKV with ⟨%ua, HKVc, HAr, HKVk⟩
          -- (#7-on) the auth row lends the auth buckets to the window
          ihave HL := srvAuthApplyResB_lend s E' (kvAuth γr.kv A') γa hM' (srvAuthAtLog_rev_pos γr.kv A') $$ HAr
          -- the apply goroutine's tokens (`apply.applyTok`), lent to the commit
          ihave HthT : apply.applyTok (GF := GF) E' $$ [Hrdk]
          · iunfold apply.applyTok; iexact Hrdk
          -- (auth-lease S3a §5) the window at the mode's table
          have HE'on : E'.authOn = true := by unfold apply.AEnv.authOn; rw [hM']; rfl
          ihave HRS : srvRestM E' γr k0 A' $$ [HRS]
          · first | iexact HRS | (rw [HE'on]; iexact HRS)
          -- (keepfix (c) step 1, G5) the committed pair at the consistent index: the image's term row
          ihave ⟨%tk, #Hpair⟩ := srvRLogLb_ciRow γr.raft A' (ciEff γ' st'.k)
            (by have hp0 : γr.raft.pre = [] := by rw [hraft]
                rw [hci', hp0]; have := uint_nat_eq sv.Metadata'.Index'; have := Hif.len
                simp only [List.length_nil, Nat.zero_add]; omega)
            $$ HA'
          -- (k0) the rest buckets the model's (`restModelAt_bk_inv`)
          ihave %hbkAt := restModelAt_bk_inv γr k0 A' (by rw [hc0, hraft]; simp) $$ [Hrli HA']
          · iframe Hrli HA'
          imod mergedCreate_window hsh hPers hReach hImg hj hx hSnap hOn hSave hPut hUR hID hName hSafe
              s γ' ci TM' E' ρ γr b' st' sv.Metadata'.Index' a t A' x' ρ.wait γp ua kv' hbkAt (loopOk_of_L hlo') srvTermPos_of_cluster_holds tk
              auth.authBkts (authBucketsAt (kvAuth γr.kv A'))
              (srvAuthApplyResB s E' (kvAuth γr.kv A')) authBkts_rest (links γr k0 ρ.lw) (prsW γr k0 γ'.ph.ls) (qo := qo)
              (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (TMh := TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (hCP := hCP γr.raft.raft.cl) (hFz := hFz γr.raft.raft.cl _) (hOb := hOb γr.raft.raft.cl _)
              (row := row) (Ch := Chan γ' ρ.lw)
            $$ [Hst Hbe Happ HKVc HRS Hr1 Hl1 HthT HL]
            with ⟨%be, %dq, %RC, %RC', %RS, %RS', %Qd, Hkc, HRC, Hbeo, Hbs, HRCS, Hback⟩
          · iframe Hpkg Hsrv1 Hkvf' Hkvi' HW' Hr1 Hl1 HthT Hst Hbe Happ HKVc HRS HL Hpair
          -- (2026-11-06, `notes/begin-tok-plan.md`) the apply thread's token (`srvGoRes`'s) pays for
          -- the snapshot's reader slot; the reader goroutine's fork token comes back
          iunfold srvGoRes at Hgr
          icases Hgr with ⟨HgrW, HgT⟩
          iunfold taReplayField at HreplayField
          icases HreplayField with ⟨%terms, #Hterms⟩
          (try wp_auto)
          -- (I-N, member-start lead 18) the snapshot's conf state the voters' (`epCsVoters`): a certifiable membership
          ihave %Hcfgv0 := srvRaftLogInv_cfg γr.raft $$ Hrli
          ihave #HcvIs : epCsSnap γr.raft (uint.nat sv.Metadata'.Index') cs' $$ []
          · iapply epCsSnap_of_voters γr.raft _ cs' Hcfgv0.1 $$ Hcv
          wp_apply (hCM s m sm sv.Metadata'.Term' sv.Metadata'.Index' (ciEff γ' st'.k) terms null cs' fv.lg kv' be dq RC RC'
              RS RS' Qd γr.raft (by rw [hci']; exact Int.le_refl _) hmo.2.1
              (by have h := Hsh.1.2.2.2.2.2.2.1 (Or.inr (Or.inr Hty)); exact ⟨h.1, h.2, Hsh.1.2.2.2.2.2.2.2⟩))
            $$ [Hlr Hkc HRC Hbeo Hbs HRCS Hm HgT]
            as %mg ⟨Hlr, HRS', Hbeo, HgT, %rc, %Dm, %cm, #Hmg, #Hml, #HszC, #Hcsom, %Hcml, Hrs, HQd⟩
          · iframe #; iframe Hlr Hkc HRC Hbeo Hbs HRCS Hm HgT
          ihave Hgr : srvGoRes s $$ [HgrW HgT]
          · iunfold srvGoRes; iframe HgrW HgT
          imod Hback $$ %Dm HRS' HQd Hbeo
            with ⟨%st3, HthT, Hst, Hbe, Happ, HKVc, HRS, #Hmimg, HAr, %Hst3⟩
          simp only [hci']
          ihave HRS : srvRestM E' γr k0 A' $$ [HRS]
          · first | iexact HRS | (rw [← HE'on]; iexact HRS)
          ihave HKV := HKVk $$ HKVc HAr
          iunfold apply.applyTok at HthT
          irename HthT => Hrdk
          -- the merged message sent: of a term committed through the applied index (the batch's
          -- term, `rnRtOk`; not `0`, a `MsgSnap`'s term), certified at the voters' conf state
          iunfold rnRtOk at Hrt
          rw [hγn]
          icases Hrt with ⟨-, (⟨%Hrt0, -⟩ | ⟨%ct, #Hct, %Hnct, %HbootCt, #Hbatch⟩)⟩
          · exfalso
            exact (Hsh.1.2.2.2.1 (by rw [Hty]; simp [MsgSnap, MsgProp, MsgReadIndex,
              MsgTransferLeader])) Hrt0
          ihave #Hcv2 := Hcv
          iunfold epCsVoters at Hcv2
          icases Hcv2 with ⟨%c0, #Hc0, %Hcs0⟩
          ihave %Hcc := csOpt_agree cs' cm c0 $$ [Hcsom Hc0]
          · iframe Hcsom Hc0
          subst Hcc

          ihave %Hcfgv := srvRaftLogInv_cfg γr.raft $$ Hrli
          imod srv_merged_sent γr A' sv.Metadata'.Index' sv.Metadata'.Term' cm γn.id ct sm sn hpos
              hi61 (by have := hmo.2.1; omega) hlenZ hltA γr.raft.raft.cfg Hcfgv.1
              ((GMap.elem_of_subseteq _ _).2 fun _ h => h) (fun _ => rfl) Hcs0 Hty hsn (by word)
              (by have := hnI; have := uint_nat_eq sv.Metadata'.Index'; omega)
            $$ [Hrli HA' Hsm Hct] with #Hsm'
          · iframe Hrli HA' Hsm Hct
          -- (#7-on's `merged_imageOn`) the image's certificate: the auth buckets the lent part's
          ihave Hmi : |={⊤}=> kvAppliedOn γr.raft γr.kv A' x'
                (kvAuth γr.kv A') (kvLeases γr.kv A') ∗
              □ (srvNet (GF := GF) γr.raft.raft).img sv.Metadata'.Index' Dm $$ [Hka]
          · iapply (merged_imageOn s γ' ci TM' E' ρ γr γa sv.Metadata'.Index' A' x' _ Dm hM'
              hlenZ ⟨hc0, hlog0⟩ (links γr k0 ρ.lw) (prsW γr k0 γ'.ph.ls) (CIPc γr.raft.raft.cl) HkS
              (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))))
            iframe Hsrv1 Hka Hmimg; ipureintro
            obtain ⟨r0, hQ, hr⟩ := Hst3.1
            exact authBucketsAt_congr _ Dm r0 hr hQ
          imod Hmi with ⟨Hka, #Himg'⟩
          -- (W02 `hBF`) the destination entered: the sender's evidence on the server's fixed cluster
          imod srv_snapStepped_of_sent γr.raft γn.id
            { sm with snap := some (memSnapMade sv.Metadata'.Index' sv.Metadata'.Term' cm []) } Hty $$ Hrli Hsm' with #Hstp
          imod srvMerged_bundle γr.raft.raft m rc sm γn.id cm sv.Metadata'.Index'
              sv.Metadata'.Term' Dm Hty
            $$ [Hml HszC Hsm' Hstp Hrs Himg'] with Hbun
          · iframe Hml HszC Hsm' Hstp Hrs Himg'
          (try wp_auto)
          wp_apply (hSMS s mg m rc fv.lg fv.memberID stg tr γNt SN TSN lidt) $$ [Hgr Hlr Hbun]
            as ⟨Hgr, Hlr⟩
          · iframe #; iframe Hgr Hlr; rw [HγNt]; iframe Hbun
          (try wp_auto)
          have hF3 : loopOkL γ' st3 sv.Metadata'.Index' ∧ ciEff γ' st3.k = sv.Metadata'.Index' :=
            by rw [Hst3.2.2.2]; exact ⟨hlo', hci'⟩
          iapply Hfin $$ %st3 %hF3 Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
        · (try wp_auto)
          wp_apply (hGTo.1 m (DFrac.own 1) DFrac.discard false sm) $$ [Hm] as Hm
          · iframe #; iframe Hm
          (try wp_auto)
          wp_apply (hRSn γm s sm.msg.To' (W64 2)) $$ []
          · iframe #
          (try wp_auto)
          iapply Hfin $$ %st' %hF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
      · itrivial
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · -- `default`
    (try wp_auto)
    iapply Hfin $$ %st' %hF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
end proof

end EtcdGrove
end Perennial
