/-
`EtcdServer.snapshot` (2026-10-30, the repair: a theorem, until then the trust-boundary axiom;
2026-10-31, the snapshot track: proved, lean's old proof (`SnapTakeProof.lean`, deleted) rewired over `CreateSnapshot`'s
registry-free spec, the snapshot certified by `srv_snap_make`).

The walk (`server.go:2107-2160`): with `toDisk`, the `Info` log (the member id's string, the
applied and disk snapshot indices, `SnapshotCount`, `forceDiskSnapshot`), `forceDiskSnapshot :=
false`, `s.KV().Commit()` (its contract); `CreateSnapshot(ep.appliedi, ep.confState, nil)`, its
snapshot certified first (`srv_snap_make`: registered in the cluster's registry, so valid):
`ErrSnapOutOfDate` returns (`errors.Is` of a leaf error), any other error is not returned, so the
`Panic` is dead; `ep.memorySnapshotIndex := ep.appliedi`; `verifyConsistentIndexIsLatest(snap,
ci)` (the consistent index read through its interface, `wp_ci_get`); with `toDisk`, `SaveSnap`
(`saveSnapOk`), `ep.diskSnapshotIndex := ep.appliedi`, `Release` (the removal facts below `ai` from
the removal counter's lower bound; restart S6a: until then the applied index's), the `Info` log.
-/
module

public import Proof.AbstractBullets
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__snapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.verifyConsistentIndexIsLatest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Spec.go_etcd_io.raft.v3.MemoryStorage__CreateSnapshot
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.errors.Is
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Bool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyKVCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RaftLoopFreeze
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -16% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver.cindex

/-- `uint64` is not an interface type (as `InvStart.lean`'s: `String()` on a `types.ID`). -/
instance notInterface_uint64_snapshot [GooseExts] : go.NotInterface go.uint64 :=
  ⟨by unfold go.uint64; trivial⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- Loading `ci` changes only `k`, and not `ciEff` (`EtcdServer__apply.lean`'s `stLoaded_facts`). -/
theorem stLoaded_facts_snap (γ : ApplyNames) (st : ApplyState) :
    (stLoaded γ st).pending = st.pending ∧ (stLoaded γ st).p = st.p ∧
      ciEff γ (stLoaded γ st).k = ciEff γ st.k := by
  unfold stLoaded
  split
  · rename_i h
    refine ⟨rfl, rfl, ?_⟩
    unfold ciEff
    rw [ite_eq_left h]
    split <;> rfl
  · exact ⟨rfl, rfl, rfl⟩

/-- (2026-11-03, R2b-1 stage 5) A committed log `L` of length `n` ending at the term `t`, a prefix of
the handed log `lw`: `lw`'s entry at `n` has the term `t` (what the apply thread's `SaveSnap` at
`n` takes, `rnDur_ownSnap_au`). -/
theorem snap_handed_entry (L lw : List LogEntry) (n : Nat) (tm : w64) (hlen : L.length = n)
    (hpos : 0 < n) (hlast : L.getLast?.map LogEntry.term = some tm) (hpfx : L <+: lw) :
    ∃ e : LogEntry, lw[n - 1]? = some e ∧ e.term = tm := by
  obtain ⟨u, rfl⟩ := hpfx
  cases hl : L.getLast? with
  | none => rw [hl] at hlast; cases hlast
  | some x =>
    rw [hl] at hlast
    refine ⟨x, ?_, Option.some.inj hlast⟩
    rw [List.getElem?_append_left (by omega)]
    rw [List.getLast?_eq_getElem?, hlen] at hl
    exact hl

set_option maxHeartbeats 1600000 in
theorem EtcdServer.snapshot.wp_proofLink
    (link : ReadNames → GName → TLink GF)
    (raw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (hMove : ∀ γ γr lw, lkMoveK γ (link γr lw) iprop(True))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hCS : MemoryStorage.CreateSnapshot.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hVer : verifyConsistentIndexIsLatest.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hBool : zap.Bool.spec (GF := GF) (hG := hG))
    -- (d4-hSC lentstart) the commit's request, the stored-index window's (`commitReqD_freeze`): the hooks' callees
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hTP : srvTermPos_of_cluster.law (GF := GF)) (qo : Option Qp := none)
    -- (I-L; option (b) C1, 2026-12-14) the server's CI and hook predicates, and the CI predicate's projection to
    -- `srvCIP` (the commit's save, `commitReqD_freezeAt`)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hCP : ∀ cl greg gdn k tm rt, CIPc cl greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H)
    -- (I-L; D1b, 2026-12-14) the commit's relational freeze law at the batch lock's family
    (hFzD : ∀ cl, tmFreezeDLawH (GF := GF) (hG := hG) cl (TMsc cl) (CIPc cl) (TMsch cl) := by
      exact fun cl => tmFreezeDLawH_of (tmFreezeDLaw_default cl _ (fun _ _ _ _ _ => by iintro H; iexact H)))
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan) :
    EtcdServer.snapshot.spec (GF := GF) (hG := hG) link raw qo CIPc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) := by
  intro s γ ci TM E ρ γr γw b ep st ai at' cs a t x toDisk ms γs nk sl γp ua q γn Rm Rt Own Cb Hn rt k0 Hloop Hci Hrel
    Hpos Hsz Hγn Hpre
  cases toDisk
  all_goals (
  wp_start as ⟨Hrtm, #Hsrv, #Hsa, Hss, #Hfz, #Hnal, Hstor, #Hdisk, #Hal, #Hsdir, HRt, #Hrms, #Hecs, #Hft, ⟨%kv, #Hkvf, #Hiskv, %Hkve⟩, #Hwp, Hai,
    Hat, Hcs, Hst, Hbe, Happ, Hlr, HKV, Hwt, #Hwh, Htt, #Hsup⟩
  -- (R2b-1 stage 5) the applied log's committed lower bound, kept from `srvSnapStor`
  iunfold srvSnapStor at Hstor
  icases Hstor with ⟨Hmsi, #HappliedAt, #Hncl, #Hrli, ⟨%Aw, #HAw, %HAwp⟩⟩
  ihave Hstor : srvSnapStor ms γs γr nk ai at' $$ [Hmsi]
  · iunfold srvSnapStor; iframe Hmsi HappliedAt Hncl Hrli; iexists Aw; iframe HAw; ipureintro; exact HAwp
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨%Hrd, #Hsci, -, ⟨%sv, #Hfl'⟩, #Hat0, -, #Hrn⟩
  ihave #Hat0' := Hat0
  ihave #Hsci' := Hsci
  iunfold isServerCI at Hsci'
  icases Hsci' with ⟨#Hcif, #Hcii, #Hcinv, -⟩
  iunfold srvFieldsAtM at Hfl'
  icases Hfl' with ⟨#Hlg, #Hlgnn, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmid, -, -, -, -, -, #Hbh⟩
  ihave #Hsa' := Hsa
  iunfold isServerApplyAll at Hsa'
  icases Hsa' with ⟨%wt, %msc, %sc, -, -, -, -, #Hsc, -, -, -, -⟩
  iunfold srvSnapState at Hss
  icases Hss with ⟨%d, %m, %f, Hd, Hm, Hf, %Hdm, #Hms, #Hlb⟩
  ihave #Hlb0 := memSnapLb_mono γs (uint.nat sl) 0 (Nat.zero_le _) $$ Hlb
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Praft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Pcix : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Pstor : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_auto
  wp_apply hLg s sv.lg $$ [$Hlr] as ⟨-, Hlr⟩
  · iframe #
  (try wp_auto))
  · -- no disk: straight to `CreateSnapshot`
    iunfold epConfState at Hcs
    icases Hcs with ⟨Hcs, #Hcsok⟩
    ihave #Hrinit := go_etcd_io.raft.v3.isInitialized_access $$ Praft
    unfold go_etcd_io.raft.v3.isInitialized
    icases Hrinit with ⟨%e1, %e2, %e3, %e4, %e5, %_, %_, %_, %_, %_, #Hrinit⟩
    iNamed Hrinit
    icases ErrSnapOOD with ⟨%eood, #Heood⟩
    iunfold EtcdGrove.errorsNewVar at ErrSnapOODNew
    icases ErrSnapOODNew with ⟨%xs, #Hxs, -⟩
    icombine Heood Hxs gives %Heq
    subst Heq
    (try wp_auto)
    wp_apply (wp_srv_createSnapshot hCS ms γs γr nk ai at' cs _ k0 Hpos Hsz) $$ [Hstor]
      as %snap' %err ⟨#Hlbi, Hres⟩
    · iframe #; iframe Hstor
    icases Hres with (⟨%Herr, %c, %Vc, %HcscV, Hsnap, #HsvS⟩ | %Herr)
    rotate_left
    · -- `ErrSnapOutOfDate`: `errors.Is` is `true`, return
      obtain ⟨-, Herr⟩ := Herr
      subst Herr
      (try wp_auto)
      obtain ⟨Hptr, Hleaf, HnoIs⟩ := errorString_leaf xs
      wp_apply hIs (· = interface.mkOk
          (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xs) (fun _ => False)
          _ _ (fun tii h => by cases h; exact Hptr)
          (_root_.Perennial.errors.treeTyped_pointer _ _ Hptr) $$ []
        as %bis ⟨-, %Hb, -⟩
      · iframe #
        isplitl
        · iapply _root_.Perennial.errors.errorIsTree_leaf _ (fun _ => False) _ Hleaf HnoIs
        ipureintro; rfl
      rw [Hb _ rfl Hptr rfl]
      (try wp_auto)
      iapply HΦ
      iframe Hrtm HRt
      iexists st
      iframe Hai Hat Hst Hbe Happ Hlr HKV Hfz Hwt Htt Hsup
      isplitl [Hd Hm Hf]
      · iunfold srvSnapState
        iexists d, m, f
        iframe Hd Hm Hf Hms Hlbi
        ipureintro; exact Hdm
      isplitl [Hcs]
      · iunfold epConfState; iframe Hcs Hcsok
      ipureintro; exact ⟨Hloop, rfl⟩
    · -- created at `ai`
      subst Herr
      imod ownSnapV_persist _ _ _ $$ Hsnap with #HsnapV
      ihave #Hsnap := ownSnapV_M _ _ _ $$ HsnapV
      (try wp_auto)
      -- `verifyConsistentIndexIsLatest(snap, s.consistIndex.ConsistentIndex())`
      wp_bind (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #()))
      iapply (wp_ci_getOpt (Rw := TRow.triv) hCI _ γ qo ci b rt st Hloop.1 (link γr ρ.lw)
        (hMove γ γr ρ.lw)) $$ [Hst Hbe Hrtm]
      · iframe #; iframe Hst Hbe Hrtm
        iapply ciLoadSupC_get; iexact Hsup
      iintro ⟨Hst, Hbe, Hrtm⟩
      wp_apply hVer snap' (memSnapMade ai at' c []) (ciEff γ st.k) (by exact Hci) $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe Hrtm HRt
      iexists stLoaded γ st
      obtain ⟨hlp, hlpp, hlc⟩ := stLoaded_facts_snap γ st
      iframe Hai Hat Hst Hbe Happ Hlr HKV Hfz Hwt Htt
      isplitl [Hd Hm Hf]
      · iunfold srvSnapState
        iexists d, ai, f
        iframe Hd Hm Hf Hms Hlbi
        ipureintro; exact ⟨Hdm.1, Int.le_refl _⟩
      isplitl [Hcs]
      · iunfold epConfState; iframe Hcs Hcsok
      isplitr
      · iapply (ciLoadSupC_of_loaded _ _ _ _ _ (stLoaded_idem γ st))
      ipureintro
      refine ⟨⟨by rw [hlp]; exact Hloop.1, by rw [hlpp, hlc]; exact Hloop.2⟩, hlc⟩
  · -- `toDisk`: the `Info` log, `forceDiskSnapshot := false`, `KV().Commit()`
    wp_apply hMID s sv.memberID $$ []
    · iframe #
    (try wp_auto)
    -- (`wp_apply_core`: `wp_apply` would resolve `zap.String` too, the receipt's step)
    wp_apply_core hIDS sv.memberID
    · iPkgInit
    iintro %ids -
    -- (S6) a Go step gives a time receipt, for the commit's write token
    repeat (
      fail_if_success wp_bind (App (Val (GoInstruction _)) (Val _))
      first | wp_pure | wp_load | wp_store | wp_alloc_auto)
    wp_bind (App (Val (GoInstruction _)) (Val _))
    iapply wp_go_step_receipt'
    case hv => first | rfl | simp [val.isPanic] | decide | exact isPanic_intoVal _
    inext
    iintro Hr Hlc
    iapply wp_value'
    wp_apply hStr as %f0 -
    (try wp_auto)
    wp_apply hU64 as %f1 -
    (try wp_auto)
    wp_apply hU64 as %f2 -
    (try wp_auto)
    wp_apply hU64 as %f3 -
    (try wp_auto)
    wp_apply hBool as %f4 -
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hLg s sv.lg $$ [$Hlr] as ⟨-, Hlr⟩
    · iframe #
    wp_apply hInfo sv.lg $$ []
    · iframe #
    (try wp_auto)
    wp_apply hKV s kv $$ []
    · iframe #
    -- (S6) `Commit()`: the writer's tokens lent by the row, a write token from the budget
    -- (strict M1) `KV.Commit.contract` at the KV's dynamic type (`shapes.law`), at the store's
    -- backend share (lent by the row) and the trivial commit request; the budget's token unused
    imod srvApplyKVCore_commit s E γw x ua γp (Chan γ ρ.lw) $$ Hwp Hr Hlc HKV with ⟨%B, Hmb, Htie, -, HKVc⟩
    ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    ihave %Hsh := hsh.1 kv E.γ $$ Hiskv
    obtain ⟨kty, kvv, Hkveq, -, -, -, -, -, -, -, -, hCommitC, -⟩ := Hsh
    -- (d4-hSC lentstart) the commit's request: the stored-index window's (`commitReqD_freeze`), so that the commit's
    -- data stores the consistent index (at least `ai`), closed at once (`unfreeze`)
    iunfold srvBeHooked at Hbh
    icases Hbh with ⟨⟨%B0, %bh, %lgh, %gx, %HB0, #Hbhf, #Hbhk, #HhkAt, #HbeB0, -⟩, -⟩
    obtain ⟨HtieB0, hcK, hhP, HPkB0, -, -⟩ := HB0
    ihave %HBB0 : ⌜B = B0⌝ $$ [Htie]
    · rw [HtieB0]; iunfold srvBkTie at Htie; iexact Htie
    subst B0
    ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
    · iPkgInit
    ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
    · iPkgInit
    ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
    · iPkgInit
    iunfold srvHookLock at HbeB0
    icases HbeB0 with ⟨%Hk, #HbeB0, #Hcap, #Hcv⟩
    iunfold srvAtomicsM at Hat0'
    icases Hat0' with ⟨-, -, #Hki⟩
    ihave #Hkis := srvKVInvsM_true s E γr $$ Hki
    iunfold srvKVInvs at Hkis
    icases Hkis with ⟨-, -, #Hrl, -⟩
    ihave #Htp := srvRaftLogInv_termPos hTP _ $$ Hrl
    ihave #Hreq := hFzD γr.raft.raft.cl hOn hSave hPut hUR hID hName hSafe TRow.triv γ ci
      B.γB B.P (mvcc.api.mvccW gx) B.be bh lgh hcK (KBReal_claimHk B) hhP st Hloop.1 (link γr ρ.lw) (raw γr γ.ph.ls) Hk qo
      $$ [Hspkg Hbpkg Hschpkg Pcix Hbhk HhkAt HbeB0 Hcap Hcv Hcii Htp Hcinv]
    · iframe #
    ihave #Hsrq : mvcc.api.storageReqD (B : mvcc.api.MvccStorage) (E.Pk B) (applyThreadOpt γ qo st)
        (fun D => iprop(freezeYOpt γ qo st ∗ ⌜∃ t : w64, metaIs D (ciEff γ st.k, t)⌝)) $$ []
    · rw [HPkB0]
      -- (D11 (b) layer 2) the backend's relational request at its held resources is the storage's
      iapply mvcc.api.storageReqD_of_commitReqD
      iframe HbeB0 Hreq
    ihave Hkv' : □ mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
    · rw [← Hkveq]; imodintro; iexact Hiskv
    icases Hkv' with #Hkv'
    rw [Hkveq]
    simp only [interface.mkOk]
    (try wp_auto)
    iunfold apply.applyTok at Htt
    wp_apply (hCommitC E.γ (1 : Qp).half B (E.Pk B) (applyThreadOpt γ qo st)
        (fun D => iprop(freezeYOpt γ qo st ∗ ⌜∃ t : w64, metaIs D (ciEff γ st.k, t)⌝))) $$ [Htt Hmb Hst]
      as ⟨Htt, Hmb, %Dc, ⟨Hfzy, %Hmeta⟩, #Hsync⟩
    · iframe #; iframe Htt Hmb Hst
    ihave Htt : apply.applyTok (GF := GF) E $$ [Htt]
    · iunfold apply.applyTok; iexact Htt
    ihave HKV := HKVc $$ Hmb []
    · rw [HtieB0]; iunfold srvBkTie; ipureintro; rfl
    imod unfreezeOpt (Rw := TRow.triv) γ qo st (link γr ρ.lw) $$ Hcinv Hfzy with Hst
    -- (d4-hSC lentstart) the removal facts below `ai`, from the supply at the commit's synced data and (WAL lead 80)
    -- the handed log's positive-WAL witness: the handed log is at least `ai > 0` long (`rnWalHanded`), and
    -- `rnWalTokA`'s conversion turns it into `Hn`
    obtain ⟨tc, Hmeta⟩ := Hmeta
    ihave ⟨Hwt, #Hhn⟩ := rnWalTokA_hn γn (srvRAddr s) q Own Cb Hn $$ Hwt
    ihave #Hwh0 := Hwh
    iunfold rnWalHanded at Hwh0
    icases Hwh0 with ⟨%lw0, #Hwlb0, -, %Hwn0, -⟩
    ihave Hhn0 : Hn $$ []
    · iapply Hhn $$ Hwlb0
      ipureintro
      intro h0
      rw [h0] at Hwn0; simp at Hwn0; word
    ihave #Hrms' := Hrms
    iunfold srvRmSup at Hrms'
    iapply wp_ncfupd _ _ rfl
    iintro HncR
    imod Hrms' $$ [] Hhn0 HRt HncR with ⟨HncR, HRt, #HownAi, #Hrmf⟩
    · iunfold srvKVSyncedAt
      iexists B, Dc, ciEff γ st.k, tc
      isplitr
      · ipureintro; exact ⟨HtieB0, Hmeta, Hci⟩
      rw [← mvcc.api.etcdStorage_synced]; iexact Hsync
    imodintro
    iframe HncR
    (try wp_auto)
    -- `CreateSnapshot(ep.appliedi, ep.confState, nil)`
    iunfold epConfState at Hcs
    icases Hcs with ⟨Hcs, #Hcsok⟩
    ihave #Hrinit := go_etcd_io.raft.v3.isInitialized_access $$ Praft
    unfold go_etcd_io.raft.v3.isInitialized
    icases Hrinit with ⟨%e1, %e2, %e3, %e4, %e5, %_, %_, %_, %_, %_, #Hrinit⟩
    iNamed Hrinit
    icases ErrSnapOOD with ⟨%eood, #Heood⟩
    iunfold EtcdGrove.errorsNewVar at ErrSnapOODNew
    icases ErrSnapOODNew with ⟨%xs, #Hxs, -⟩
    icombine Heood Hxs gives %Heq
    subst Heq
    (try wp_auto)
    wp_apply (wp_srv_createSnapshot hCS ms γs γr nk ai at' cs _ k0 Hpos Hsz) $$ [Hstor]
      as %snap' %err ⟨#Hlbi, Hres⟩
    · iframe #; iframe Hstor
    icases Hres with (⟨%Herr, %c, %Vc, %HcscV, Hsnap, #HsvS⟩ | %Herr)
    rotate_left
    · -- `ErrSnapOutOfDate`: `errors.Is` is `true`, return
      obtain ⟨-, Herr⟩ := Herr
      subst Herr
      (try wp_auto)
      obtain ⟨Hptr, Hleaf, HnoIs⟩ := errorString_leaf xs
      wp_apply hIs (· = interface.mkOk
          (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xs) (fun _ => False)
          _ _ (fun tii h => by cases h; exact Hptr)
          (_root_.Perennial.errors.treeTyped_pointer _ _ Hptr) $$ []
        as %bis ⟨-, %Hb, -⟩
      · iframe #
        isplitl
        · iapply _root_.Perennial.errors.errorIsTree_leaf _ (fun _ => False) _ Hleaf HnoIs
        ipureintro; rfl
      rw [Hb _ rfl Hptr rfl]
      (try wp_auto)
      iapply HΦ
      iframe Hrtm HRt
      iexists st
      iframe Hai Hat Hst Hbe Happ Hlr HKV Hfz Hwt Htt Hsup
      isplitl [Hd Hm Hf]
      · iunfold srvSnapState
        iexists d, m, false
        iframe Hd Hm Hf Hms Hlbi
        ipureintro; exact Hdm
      isplitl [Hcs]
      · iunfold epConfState; iframe Hcs Hcsok
      ipureintro; exact ⟨Hloop, rfl⟩
    · -- created at `ai`
      subst Herr
      imod ownSnapV_persist _ _ _ $$ Hsnap with #HsnapV
      ihave #Hsnap := ownSnapV_M _ _ _ $$ HsnapV
      (try wp_auto)
      -- `verifyConsistentIndexIsLatest(snap, s.consistIndex.ConsistentIndex())`
      wp_bind (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #()))
      iapply (wp_ci_getOpt (Rw := TRow.triv) hCI _ γ qo ci b rt st Hloop.1 (link γr ρ.lw)
        (hMove γ γr ρ.lw)) $$ [Hst Hbe Hrtm]
      · iframe #; iframe Hst Hbe Hrtm
        iapply ciLoadSupC_get; iexact Hsup
      iintro ⟨Hst, Hbe, Hrtm⟩
      wp_apply hVer snap' (memSnapMade ai at' c []) (ciEff γ st.k) (by exact Hci) $$ []
      · iframe #
      (try wp_auto)
      -- `SaveSnap`, `Release`
      iunfold srvSnapDisk at Hdisk
      icases Hdisk with ⟨%stp, #Hstf⟩
      -- (restart S6a) `Release`'s directory, at the same storage
      iunfold srvSnapDirR at Hsdir
      icases Hsdir with ⟨%stp', %ss, %sd, %γd, %img, ⟨%hd, #Hsws⟩, #Hstf', #Hssd, #Hdinv⟩
      icombine Hstf Hstf' gives %Hstpeq
      have Hstpeq' : stp = stp' := by
        simp only [interface.mkOk, GoInterface.ok.injEq] at Hstpeq
        injection Hstpeq with _ h; exact go.intoVal_inj h
      subst Hstpeq'
      (try wp_auto)
      ihave #Hsnap' := HsnapV
      iunfold ownSnapV at Hsnap'
      icases Hsnap' with ⟨%ds, %pm, %uf, %Hnn, #HD, #Hd', #HM, #HmV, #Hpb⟩
      -- (2026-10-31) the WAL contract's `SaveSnap`, at the apply thread's share of the WAL (wal-link L3: the
      -- contract and the reader token in the share)
      iunfold rnWalTokA at Hwt
      icases Hwt with ⟨%st0, #Hst0, Hwo, Hwap, #Hdur, ⟨Hrdw, HsdA⟩, #Hsave, #Hsdo, %Hsdo1, #Hcb, #Hbc, -⟩
      icombine Hstf Hst0 gives %Hsteq
      have Hsteq' : st0 = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.storage.ty) #stp := by
        first | exact Hsteq.symm | exact Hsteq.2.symm
      subst Hsteq'
      -- the directory's snapshotter the storage's (`isWalStorage_ss_agree`)
      ihave %Hss := isWalStorage_ss_agree (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) hd γn.wal.h ss γn.ss $$ [Hsws Hsave]
      · iframe Hsws Hsave
      subst Hss
      ihave %Hsok := isWalStorage_ok _ _ _ $$ Hsave
      obtain ⟨si, Hsieq⟩ := Hsok
      -- (wal-link L3, F2; Hm1 route (B)) the snapshot's metadata canonical at the presence bit `al` of its
      -- conf state's `AutoLeave` pointer (`srv_smPtsV_metaC`: `CreateSnapshot`'s clone sets every other pointer)
      ihave ⟨%al, %ufm, #Hm1⟩ := srv_smPtsV_metaC pm _ $$ HmV
      -- (F2) the conf state the applied members' (`Hcsc`, among the voters; C2): not the zero one, the record below layer 1's bound
      -- (`srv_csF2`, the cluster's voters `srvRaftLogInv_cfg`); the index below `2^61` (the snapshot valid)
      ihave %Hcfg := srvRaftLogInv_cfg γr.raft $$ Hrli
      obtain ⟨Hcsc, HVne, HVsub⟩ := HcscV
      obtain ⟨HF2z, HF2e⟩ := srv_csF2 c Vc Hcsc HVne
        (Nat.lt_of_le_of_lt (GMap.subseteq_size HVsub) Hcfg.2)
        (memSnapMade ai at' c []).Metadata' rfl
      ihave #HsvS2 := HsvS
      iunfold snapshotValid at HsvS2
      icases HsvS2 with ⟨%lv, %mv, -, -, -, %Hfv⟩
      have HF2i : uint.nat (memSnapMade ai at' c []).Metadata'.Index' < 2 ^ 64 - 1 := by
        have h1 := Hfv.1
        have h2 := Hfv.2.2.2.2.1
        omega
      ihave #HSaveSnap := walSaveSnapCH_spec _ γn.wal.h γn.ss si Hsieq q snap' pm DFrac.discard
        (memSnapMade ai at' c []).Metadata' al ufm
        (fun Hs => iprop(walHistLb γn.wal.h (Hs ++ [WalOpG.snap (memSnapMade ai at' c []).Metadata' al]) ∗
          token γn.wal.app ∗ walHistShLbK γn.walK.γs (Hs ++ [WalOpG.snap (memSnapMade ai at' c []).Metadata' al]) ∗
          ⌜∃ σ, walRead (Hs ++ [WalOpG.snap (memSnapMade ai at' c []).Metadata' al]) = some σ ∧
            uint.nat (memSnapMade ai at' c []).Metadata'.Index' ≤ σ.commit⌝))
        true HF2z HF2i (HF2e al) $$ Hsave
      have Hsieq0 := Hsieq
      simp only [interface.mkOk, GoInterface.ok.injEq] at Hsieq
      subst Hsieq
      ihave #Hm' : smOpt pm DFrac.discard (memSnapMade ai at' c []).Metadata' $$ []
      · iunfold smOpt; iright; iapply smPtsV_smPts $$ HmV
      -- (R2b-1 stage 5) the `SaveSnap` as the WAL contract's atomic update (`rnDur_ownSnap_au`):
      -- the handed log holds the snapshot's index at its term (the applied log's, committed)
      iunfold rnWalHanded at Hwh
      icases Hwh with ⟨%lw, #Hwlb, #Hwc, %Hwn, #Hwsy⟩
      iunfold srvRLogLb at HAw
      icases HAw with ⟨#HAc, -⟩
      ihave %Hag := isCommittedLogLb_agree γr.raft.raft.cl _ lw $$ [HAc Hwc]
      · rw [← Hγn]; iframe HAc Hwc
      obtain ⟨HAlen, HAlast⟩ := HAwp
      have hLlen : (srvLE γr.raft Aw).length = uint.nat ai := by
        simp only [srvLE, Hpre, List.nil_append, List.length_map]; word
      have hpos' : 0 < uint.nat ai := by word
      have hLpfx : srvLE γr.raft Aw <+: lw := by
        rcases Hag with h | h
        · exact h
        · have := h.length_le
          have hq : lw = srvLE γr.raft Aw := h.eq_of_length (by omega)
          rw [hq]; exact List.prefix_refl _
      have hAne : Aw ≠ [] := by intro h0; rw [h0] at HAlen; simp at HAlen; word
      have hLlast : (srvLE γr.raft Aw).getLast?.map LogEntry.term = some at' := by
        rcases HAlast with h0 | h0
        · exact absurd h0 hAne
        · simp only [srvLE, Hpre, List.nil_append, List.getLast?_map, Option.map_map]
          simpa [EntryModel.toLE, Function.comp_def] using h0
      obtain ⟨e, He, Het⟩ := snap_handed_entry _ lw _ at' hLlen hpos' hLlast hLpfx
      -- (#92 D22, local form) the handed log non-empty: the WAL's first record synced (the notifyc payload)
      ihave #Hsy1 : walSyncedNzK γn.walK.γs γn.wal.h $$ []
      · icases Hwsy with (%hlw | #H1)
        · iexfalso; ipureintro
          have := hLpfx.length_le
          rw [hlw, hLlen] at this; simp at this; omega
        · iexact H1
      -- (R2d, Q14 (a)) the snapshot's certificate, for the WAL record's
      ihave #HsvW : snapshotValid γn.node.cl (SnapshotM.mk [] (memSnapMade ai at' c []).Metadata') $$ []
      · rw [Hγn]; iExactEq HsvS; rfl
      -- (P5) the snapshot directory's durability at the index (`WalNamesK.sd`), by `rnWalTokA`'s
      -- own-snapshot hook at the exact index covered by the synced commit
      ihave #Hsdi : □ γn.walK.sd (memSnapMade ai at' c []).Metadata'.Index' $$ []
      · iintro !>; iapply Hsdo; rw [Hsdo1]; iExactEq HownAi; rfl
      ihave HAU := rnDurK_ownSnap_law_holds γn.node γn.id γn.walK γn.wal.h (memSnapMade ai at' c []).Metadata'
        lw e al (by simpa [memSnapMade] using hpos') (by simpa [memSnapMade] using He)
        (by simpa [memSnapMade] using Het) (by have h1 := Hfv.1; have h2 := Hfv.2.2.2.2.1; omega)
        $$ Hdur Hwap Hwlb HsvW Hsdi Hsy1 Hbc
      ihave HAU := rnDurK_au_hist γn.node γn.id γn.walK γn.wal.h _ _ $$ Hdur HAU
      wp_bind (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty)
        go!"SaveSnap" #stp)) (Val #snap'))
      iapply HSaveSnap $$ [Hwo Hrdw HAU]
      · iframe Hwo Hrdw HAU; iframe #
      inext
      iintro %serr ⟨%Hserr, Hwo, Hrdw, -, %Hsw, ⟨-, Hwap, #Hprefix, %Hread⟩, #HsyncW, #Hwrec⟩
      subst Hserr
      -- A commit-only Save can be unsynced on receipt of notifyc. SaveSnap
      -- syncs the entire prefix through the snapshot record before Release.
      obtain ⟨σp, hrp, hcp⟩ := Hread
      wp_auto_lc 1
      iapply (wp_ncfupd _ _ rfl)
      unfold ncfupd
      iintro HncW
      imod rnDurK_syncedCommit γn.node γn.id γn.walK γn.wal.h γn.wal.app (Or.inl rfl) _ σp hrp
        $$ Hdur HncW Hlc1 Hwap Hprefix [] with ⟨HncW, Hwap, #Hclb⟩
      · iExactEq HsyncW; simp
      have hcai : uint.nat ai ≤ σp.commit := hcp
      ihave #HaiLb := rnCommitLb_le γn.walK.γc hcai $$ Hclb
      imodintro
      iframe HncW
      (try wp_auto)
      -- (wal-link L3) `Release`, the WAL contract's law: the records read (`rnDur_read_au`)
      ihave HRAU := rnDurK_read_au γn.node γn.id γn.walK γn.wal.h $$ Hdur Hwap
      ihave #HRel := rnRelease_spec _ γn.wal.h γn.ss _ Hsieq0 q snap' pm DFrac.discard DFrac.discard
          (memSnapMade ai at' c []).Metadata' γn.node γn.id sd γd img Rm Hsw.length (memSnapMade ai at' c []).Metadata'
          (token γn.wal.app) rfl $$ Hsave
      ihave Hrdw : iprop(walStorRd (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) γn.wal.h ∗ rnSnapShrOf γn.node γn.id) $$ [Hrdw HsdA]
      · iframe Hrdw HsdA
      wp_apply HRel $$ [Hwo Hrdw HRAU] as %rerr ⟨Hwo, Hrdw, -, -, Hwap, %Hrerr⟩
      · iframe Hwo Hrdw HRAU Hm' Hssd Hdinv Hwrec; iframe #
        iintro !> %j %hj
        iapply Hrmf $$ [] %j %hj
        iapply Hcb $$ %(uint.nat ai) HaiLb
      have hrerr : rerr = GoInterface.nil := by
        rcases Hrerr with h | h
        · exact h
        · exact absurd (Hrel.1 γn.ss) h
      subst hrerr
      ihave Hwt : rnWalTokA γn (srvRAddr s) q Own Cb Hn $$ [Hwo Hwap Hrdw]
      · iunfold rnWalTokA; iexists _; iframe Hst0 Hwo Hwap Hdur Hrdw Hsave Hsdo Hcb Hbc Hhn; ipureintro; exact Hsdo1
      (try wp_auto)
      wp_apply hGI pm DFrac.discard (memSnapMade ai at' c []).Metadata' $$ [] as -
      · iframe #
      wp_apply hU64 as %f5 -
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 ⟨-, -⟩
      (try wp_auto)
      wp_apply hInfo sv.lg $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe Hrtm HRt
      iexists stLoaded γ st
      obtain ⟨hlp, hlpp, hlc⟩ := stLoaded_facts_snap γ st
      iframe Hai Hat Hst Hbe Happ Hlr HKV Hfz Hwt Htt
      isplitl [Hd Hm Hf]
      · iunfold srvSnapState
        iexists ai, ai, false
        iframe Hd Hm Hf Hms Hlbi
        ipureintro; exact ⟨Int.le_refl _, Int.le_refl _⟩
      isplitl [Hcs]
      · iunfold epConfState; iframe Hcs Hcsok
      isplitr
      · iapply (ciLoadSupC_of_loaded _ _ _ _ _ (stLoaded_idem γ st))
      ipureintro
      refine ⟨⟨by rw [hlp]; exact Hloop.1, by rw [hlpp, hlc]; exact Hloop.2⟩, hlc⟩

/-- I-L. The plain server instance of the batch link. -/
theorem EtcdServer.snapshot.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hCS : MemoryStorage.CreateSnapshot.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hCI : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hVer : verifyConsistentIndexIsLatest.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hBool : zap.Bool.spec (GF := GF) (hG := hG))
    -- (d4-hSC lentstart) the commit's request, the stored-index window's (`commitReqD_freeze`): the hooks' callees
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hTP : srvTermPos_of_cluster.law (GF := GF)) :
    EtcdServer.snapshot.spec (GF := GF) (hG := hG) :=
  EtcdServer.snapshot.wp_proofLink (fun γr lw => srvLink γr.raft.raft lw) (fun _ _ _ => iprop(True))
    (fun γ γr lw => lkMoveK_srvLink γ γr.raft.raft lw) hLg hMID hIDS hKV hsh hCS hIs hCI hVer hGI hInfo
    hU64 hStr hBool hOn hSave hPut hUR hID hName hSafe hTP

end proof

end EtcdGrove
end Perennial
