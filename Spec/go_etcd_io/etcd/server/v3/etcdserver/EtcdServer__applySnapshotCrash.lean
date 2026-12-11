/- Lean-first (no Rocq counterpart).

**`s.applySnapshot(ep, ap)` at a crash-mode (lent) member** (M6b-6, d4-hsc, 2026-12-11; DRAFT for coordinator-E and
proving-2, #92): `applySnapshot.specSnapM` with the snapshot install over the data store's live-install updates
(liveinst T1, `robust/DataLive.lean`). New file beside the plain spec (no existing text changes).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applySnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLiveDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api (isMvcc mvccImage mvccLeases)
open Perennial.EtcdGrove.Robust

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`s.applySnapshot(ep, ap)` with a non-empty snapshot at a crash-mode member** (M6b-6; `specSnapM`'s statement,
the rows below changed, every other premise and row the same). Go (fork 94728676f): `OpenSnapshotBackend`
(server.go:1080) renames `<j>.snap.db` onto `db` (backend.go:71), syncs the directory (:75) and opens the new backend
(:78); `SetBackend` (server.go:1092); the stores recover; `s.be = newbe` (:1115); `Release` (:1123); `go
oldbe.Close()` (:1151-1158, not awaited). The proof passes `OpenSnapshotBackend.spec` at `c1 = ½`, `s1 = some ½`,
`c2 = srvRowShare`, `s2 = some srvRowShare`, the update `dataLive_ren` (the old open untouched: it keeps committing),
the continuation `dataLive_dur` (on `renamedDur`: the old open retires, `dataRetired n` for its commits after
`SetBackend`) then `dataLive_open` (the new open's mode `dataMdO m cl cl.IC cl.Out gic gout γo`, its tag `some is`).
Changed from `specSnapM`:
* binders: no server removal counter (`γd γt img nt hnt`); the data store `S`, raft's restart commit `c0`, the old
  backend's inode `i0` and directory `J`; the client's index reader `hIM`;
* pre: `srvLiveTaken` (the live take's output, with the store's snapshot directory) in place of `snapHeld … D
  (monoNatAuthOwn γt 1 nt)` and `snapDirInvH … img (snapRmM γt)`; `bPathQ … srvRowShare J` in place of `bPath`; the
  client's payload at the image `S.cl.KBc D D`; the old backend's stop channels at the crash mode `srvStopChansM (some
  i0)`;
* post: `srvSnapAppliedCrash` (the new backend at the crash mode at its inode, the path's share, the ticket back at
  the image's index) in place of `srvSnapAppliedM`. -/
abbrev EtcdServer.applySnapshot.specSnapCrash : Prop :=
  ∀
    (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
    (hi : uint.Z ai < uint.Z sv.Metadata'.Index')
    -- (S1b, 2026-11-17) the snapshot's conf state of at most `storage.csIdMax` ids (its voters':
    -- `snap_csIdCount`), as `ep.confState` keeps it (`epCsOk`)
    (hcsz : storage.csIdCount sv.Metadata'.ConfState' ≤ storage.csIdMax)
    (d : mvcc.KBReal) (D : backend.Data) (lgh : Loc)
    (hkb : E.BkTie = srvBkTie d)
    (hdbo : storage.dbOpensOk) (hsop : storage.snapOpensOk)
    (hP : d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ ciKeys d.P ∧ storage.hooksParams d.P)
    (hmmap : storage.openMmapOk cfg)
    -- (bkarea, 2026-11-22) the data directory shorter than `2^60` bytes (`OpenSnapshotBackend`'s,
    -- `srvSnapRO`'s)
    (hdd : cfg.DataDir'.length < 2 ^ 60)
    (tI : w64) (hmeta : metaIs D (sv.Metadata'.Index', tI))
    (st : ApplyState) (b : GoInterface)
    -- (T10s3b-13, 2026-11-27: the fork's keep guard reverted, boot fix (D); from 2026-11-24 to then
    -- strict, with `st.pending = false`, for the guard's read)
    (hle : uint.Z (ciEff γ st.k) ≤ uint.Z sv.Metadata'.Index')
    -- (d6 round (B) B2, Finding 12, E #84 7533705744) the processed-through index at most the snapshot's (`applyAll`'s
    -- `loopOk γ st ai` with `hi`, `hle`): the link's counter moves from `st.p` to the snapshot's index at the restore
    (hp : uint.Z st.p ≤ uint.Z sv.Metadata'.Index')
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A : List EntryModel)
    -- (R2d'a swap batch 2, 2026-11-06) the rest buckets' image `r0`: any, at `A`'s table
    -- (`srvRestRp`; until then the model of `A`, `srvRest E γr A`, its instance `srvRestRp_model`)
    (r0 : apply.RestM)
    (hRO : E.RO = srvRestOwnH E.authMode d.γB cl (srvObjsOn al ast lp cl d.be))
    -- (strict M1, 2026-11-06) the image's committed log `A'` (bound below, `hAA'`), the KV at the
    -- applied `A`'s model (`kvApplied`'s; the mvcc merge: by the mode), the image's state reachable
    -- and short (`dbImage`'s `imageStOk`), recording an unfinished compaction iff `u`
    (A' : List EntryModel) (u : Bool)
    (hxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A)
    (hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A'))
    -- (strict M1's, kept by R4, 2026-11-07) the image's history attaches no lease to a key (the
    -- server's KV model's, `kvRaftOf_restorable`: leases are granted and revoked, `hlease` and
    -- `lessor.Recover` restore their records, but no put carries one), so `KV.Restore.contract` has
    -- no pending item, and its `leaseOwn (mvccLeases E.γ) L ∅` is met at `Recover`'s live set.
    -- (auth-lease S3a, Draft rev 5 §5, frozen) With auth on, a key the image's history attaches
    -- to a lease attaches it to a live one of the mode's table (`keysLeasesLive`): every pending
    -- item's lease is in `Recover`'s live set (`store.Restore.spec`'s premise)
    (hnl : if E.authOn then ∀ k id, mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id →
      id ∈ (appliedTableM γr A').ids else mvcc.LogNoLease (kvModel γr.kv A'))
    (hbr : mvcc.bridgeParams d.P)
    -- (the lease-revoke plan, 2026-10-31) the `Lease` bucket in the table, tracked, no hook keys
    -- (the boot backend's, `bootOk`; the new backend's parameters are the old one's)
    (hlp : mvcc.leaseParams d.P)
    (γp : WTNames) (hrbw : receiptBound GF ≤ 2 ^ 60)
    (stp : Loc)
    -- (M6b-6, crash mode) the data store `S`, raft's restart commit `c0`, the old backend's inode `i0` in the directory
    -- `J` (the store's view `(.run true, J, i0)`, code's share of the path's claim at `J`)
    (S : SrvData GF) (c0 : Nat) (i0 J : Fs.Ino)
    -- (M6b-6) the client's index reader is the meta bucket's consistent index (`dataLive_ren`'s `hjD` at the image;
    -- at the member `dataClAt`, `metaIdxOf_encMeta`; `DataRestartOpen.dataRen_step`'s `hIM`)
    (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → S.cl.idx D' = uint.nat m.1)
    (halarm : ((backend.rbData d.P D).lookup go!"alarm").getD ∅ = ∅)
    -- (the backend-auth-split stage) the alarm bucket in the table
    (halbi : d.P.has mvcc.alarmBI ∧
      d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI)
    -- (prove-ps2-members, 2026-11-22) the membership's buckets in the table (`srvSnapRO`'s), which
    -- the cluster's `SetBackend` takes since it was proved
    (hmbP : d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI)
    (hmemb : ((backend.rbData d.P D).lookup go!"members").isSome ∧
      ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
      ((backend.rbData d.P D).lookup go!"cluster").isSome)
    (memI : GMap w64 apply.MemberM)
    (himg : membership.clusterImageOk (backend.rbData d.P D) memI)
    -- (B6′, 2026-12-04, coordinator-E #50 7402647883) the image's members the apply thread's in-memory ones
    -- (`r0`'s) by id and peer URLs: `RaftCluster.Recover.spec`'s premise (its named limit: static membership)
    (hpeer : ∀ k, (memI !! k).map apply.MemberM.peerURLs = (r0.mem !! k).map apply.MemberM.peerURLs)
    -- (#84 (ii), 2026-12-05) the image's members voters: `RaftCluster.Recover.spec`'s premise (the image is
    -- the rest model's at a committed log, `committed_voters`)
    (hvoters : membership.allVoters memI)
    (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) (dir : w64 → List GoString)
    (ps : List w64) (idm : w64)
    (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
    (hlid : c.lid = idm)
    (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
    (hbuq : apply.backendUnderQuota)
    -- (S8d's named premise, S-j1's) at the snapshot's entries `A'`: the rest model after them is
    -- the image's rest buckets, with the `lease` and `alarm` buckets set to empty (the rest model
    -- holds neither: their contents are the lessor's and the alarm store's), and the decoded members
    -- (the lease-expiry plan's S2–S4, review r1 F1, 2026-11-05) in either auth mode, the image's log
    -- extends the applied one (until then the `on` arm's alone, `snapAuthImgM`)
    (hAA' : A <+: A')
    -- (d6 round (B) B2, Finding 13; PROPOSED, pending E) the image's committed log ends at the snapshot's index (the
    -- snapshot's facts' `len`): the server's link re-forms at it after the restore
    (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
    (hA' : snapRestImgM γr d.P D A' ∧
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
    -- (the lease-expiry plan's S2–S4, 2026-11-05: until then the bucket empty, at a cluster that
    -- grants none) the image's lease bucket the records of its log's live leases
    (hlease : imageLeasesAtM γr d.P D A')
    -- (the lease-expiry plan's S2–S4, Probe 4, DRAFT 2026-11-05) the applied log after an empty
    -- prefix (`applyAll`'s raft names) and the KV names' lease mode the environment's
    -- (`srvSnapRO`'s): what the granting walk's table lemmas take (`ImageLeases.lean`)
    (hpre0 : γr.raft.pre = []) (hlmk : E.lm = γr.kv.lm)
    -- (F9) a mode the server runs in (the convention: `EtcdServer__apply.lean:44`), and the image's
    -- auth facts by it (`off`: lean's `hauthb`; `on`: `snapRecv_imageOn`'s), in place of `hoff`
    (hany : E.authMode ≠ .any) (hauthI : snapAuthImgM E.authMode γr d.P D A A')
    -- (2026-11-01, J8a-1, item 8) the payload's two-receive `notifyc` (`rnApSnap`'s), before its
    -- first receive (until then a unit bag)
    (γnc : NotifyNames)
    -- (wal-link L3, 2026-11-19) the raft node's names and the apply thread's share of the WAL (`Release`'s)
    (γw : RNNames GF) (q : Qp)
    -- (auth-lease S4 item 7b F4) outside the cluster's no-snapshot mode (`applyAll`'s payload's): the walk
    -- frees the lessor window before `Recover`
    (hns : ¬ clusterNoSnap γr.raft.raft.cl)
    -- (keepfix (c) step 1) the apply thread's mirror of the raft term field (given back), not 0: the payload's
    -- `SetRaftTerm` ran before (`applyAll`'s), and the reload stores the snapshot's pair at it
    (rt : w64) (hrt : rt ≠ W64 0),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
       -- (keepfix (c) step 1, #50) the image's stored pair is committed (its image certificate's term row,
       -- `srvImage`): the reload's `ConsistentIndex()` stores it at the mirror
       □ srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI ∗
       isServerM s γ ci TM E ρ γr ∗
       taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
       -- (sweep repairs 1, W2) the first receive's payload: the storage's WAL records at or
       -- above the snapshot's index (what `Release` takes)
       -- (wal-link L3, 2026-11-19: until then `walBaseLb (storage.walOf st) i`) the snapshot's WAL record
       taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
         iprop(∃ (j : Nat) (m : SnapshotMetadataM), walSnapRec γw.wal.h j m ∗
           ⌜m.Index' = sv.Metadata'.Index'⌝) iprop(True) ∗
       rnWalTokA γw (srvRAddr s) q ∗
       notifyRcvN γnc 0 ∗
       epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epDiskSnapAddr ep ↦ dsi ∗
       srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
       -- the apply thread's token, given back
       threadTok ∗
       -- (premise-fixes-6, until then the pure premise `cfg.Logger' ≠ null`) the configuration's
       -- logger a zap logger (`OpenSnapshotBackend`'s `openPre`)
       srvCfgAddr s ↦□ cfg ∗ zapLoggerOk cfg.Logger' ∗ structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
       structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
       snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
       -- (M6b-6, crash mode) in place of the plain `snapHeld … D (monoNatAuthOwn γt 1 nt)` and `bPath`: the live take
       -- of the image (`dataLiveTake`'s output, made by `applyAll`: the source's half claim lent to the store, the
       -- ticket in flight, the image's registry entry at `D`, the store's snapshot directory), code's share
       -- `srvRowShare` of the backend path's claim at `J` (the store's body holds the other half, `dataDbNameV`), and
       -- the client's payload at the image (`dataLive_ren`'s `cl.KBc Ds Ds`, D-T1.5: built by the caller)
       srvLiveTaken cfg.DataDir' S i0 J sv.Metadata'.Index' D ∗
       backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J ∗
       S.cl.KBc D D ∗
       (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
       -- (sweep repairs 1, B4) `ETCD_VERIFY` off (`OpenSnapshotBackend`'s `openPre`)
       ⌜EtcdVerifyOff (GF := GF)⌝ ∗
       storage.isBackendHooks hk
         ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
       applyThread γ st ∗ applyBackend γ ci b ∗
       srvApplyKVM s E ρ.wait γ ρ.lw x (kvAuth γr.kv A) ∗ srvRestRpM E γr A r0 ∗
       -- (S2–S4, review r1 F1) in either auth mode, the image's log committed (until then the `on`
       -- arm's alone, `snapAuthResM`)
       srvRLogLb γr.raft A' ∗
       lease.lessorInv lp (mvccLeases E.γ) ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
       -- (the lease-grant plan's D2, 2026-11-02) the lessor's mode, `Recover`'s premise (the
       -- lease-expiry plan's S2–S4, Q-S5, 2026-11-05: the environment's, `srvSnapRO`'s; until then
       -- revocable, which only a cluster that grants none had)
       lease.lessorModeIs (mvccLeases E.γ) (decide (E.lm = .mono)) ∗
       -- (strict M1, 2026-11-06) the KV the store's handle (`srvSnapRO`'s); mvcc's image of the
       -- image's committed log's model, its compaction revision's permit (`dbImage`'s, with `hAA'`,
       -- `hst`; `snapRecv_image`). Until then the KV's closer `srvKVCloserW` (
       -- over the API, the apply thread's `mvccOpen E.γ`), the watchable store, `certOk`, the
       -- restored log's receipt and the compaction permits at the records.
       srvKVAddr s ↦□ E.kv ∗
       mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗ E.Cp (crevOf γr.kv A') ∗
       □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗ srvWTPool E γp ∗
       rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
       -- (wal-link L3, 2026-11-19: until then the pure `storage.storageSnap stp ss`) the storage over the
       -- snapshotter `ss` (`srvSnapRO`'s)
       (∃ h : WalH GF, isWalStorage (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss) ∗
       -- (2026-11-01, J8a-1, item 8) the directory's removal fact `srvSnapRm`, as the server's
       -- bundle (`srvSnapRO`) has it (until then `snapTakenLb γt`, its first disjunct); (restart
       -- S6a) the member's removal counter `γt` (`snapRmM`), its authority at most the index plus one
       -- (M6b-6) the snapshot directory is the store's (`srvLiveTaken`'s `snapDirInvH … (dataImgG …) (dataRmG …)`)
       srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al ∗
       srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvClusterAddr s ↦□ cl ∗
       membership.isRaftCluster cl ∗
       -- (premise-fixes-6) the cluster's logger, a zap logger (`RaftCluster.Recover`'s)
       (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
       -- (recover-proof, 2026-12-04, coordinator-E #50 7424945860) the cluster id, read-only (`Recover`'s
       -- member loop logs it): the apply thread's (`srvApRes`'s `rcCidAddr`)
       (∃ cid : w64, membership.clusterCid cl cid) ∗
       rnTransportAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t : GoInterface) ∗
       trLive γn t c rs ∗ srvMemberIDAddr s ↦□ idm ∗
       srvMembersDir cl ps dir ∗
       epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
       srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
       srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
       srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
       -- (review R1's F1, decision 5) the apply thread's quarter
       -- (M6b-6) the old backend at the crash mode, at its inode `i0`
       srvStopChansM (some i0) γr.raft.raft.cl γ d ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
       -- (F9) the auth store's `Recover` facts by the mode (`off`: `authRecoverOk`; `on`, Q2's
       -- candidate (ii): the store's invariant at the server's `E.RD` with the snapshot clause,
       -- and the image's committed log)
       snapAuthResM E.authMode s ast E.RD γr A' ∗
       -- (S8d's named premises, S-j1's: `NewServer`'s contracts of the stores on whichever backend)
       alarmApplyOk al ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
       lease.lessorCfg lp ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
       -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of
       -- a backend the apply thread opens at the protocol's names `π` over an image whose meta keys
       -- are `π.m0`, from its fresh keys and payment rights (until then of any backend at any names
       -- with `π.m0` the snapshot's, false); (keepfix (c), S2) `srvMetaSnap`'s text, at `metaTMR`
       □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
         ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
         backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
         backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
         ∀ (Ir' : IProp GF) (W : IProp GF) (b : Loc),
           backend.isBackend γB P W (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir')) b -∗
           metaSlot γB P b -∗
           applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
             go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
        (Val #ap))
    {{ RET #(); ciRaftTerm γ.ci rt ∗ srvSnapAppliedCrash s ep sv γ ci E ρ γr d A' cfg.DataDir' S c0 γn t c idm lp al ast cl ∗
      notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ rnWalTokA γw (srvRAddr s) q }}

end spec

end EtcdGrove
end Perennial
