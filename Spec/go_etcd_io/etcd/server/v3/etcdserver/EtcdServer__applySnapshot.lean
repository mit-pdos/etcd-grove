/-
`s.applySnapshot(ep, ap)` (`server.go`), under raft's contract that a `toApply` carries no
snapshot (`rnApP`: `ap.snapshot = nil`). Lean-first (no Rocq counterpart); the request path's
unit 4b (2026-10-13).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeases
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLiveDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStore
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust
open mvcc.api (isMvcc mvccImage mvccLeases)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.applySnapshot(ep, ap)` with no snapshot (`ap.snapshot = nil`, raft's contract): it returns
at once (`raft.IsEmptySnap(nil)`). -/
abbrev EtcdServer.applySnapshot.specEmpty : Prop :=
  ∀ (s ep ap : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      taSnapshotAddr ap ↦□ (null : Loc) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
      (Val #ap))
  {{ RET #(); True }}

/-- **`s.applySnapshot(ep, ap)` with a non-empty snapshot, in the server's auth mode** (D22 receiver epochs, S8d, 2026-10-26;
`notes/snapshot-s8-plan.md`): the snapshot `sv` newer than the applied index `ai` (Go panics
otherwise), its backend file `snapDBPath (config.snapDirOf cfg.DataDir) i` holding the image `D` (its metadata, `metaIs`, at the
snapshot's index and the image's stored term `tI`, D22 J7b: until then the snapshot's
`Metadata.Term`, which the image's certificate does not give and the proof does not need, the term
only naming the consistent index's protocol at the new backend), the apply thread's resources
before. (Strict M1, 2026-11-06: over mvcc's API, the draft's §3c-§3d) The image is the
certificate's (`dbImage`, unpacked: the committed log `A'` extending the applied `A`, mvcc's
`mvccImage` of its model's history and compaction revision, recording an unfinished compaction iff
`u`, the state reachable and short, `imageStOk`, and that compaction revision's permit `E.Cp`): the
proof opens the new backend over it (`dbImageA_open.law`, over `etcdStorage_open.law`) and restores
the store by `KV.Restore.contract` at the update `kvAus`' restore builder makes
(`restoreArgs.law`), its open token the apply thread's (`apply.cmpOwn`), the old backend's share
the apply thread's (`apply.kvBk`). Until then the store's internals: the restored log `[[], []] ++
R`, its key image at the records `r` (`keyImageM`), `restoreLogOk`, the receipt `restoreRcptM`, the
permits `crevPermAt`, the store's certificate `certOk`, the KV's closer `srvKVCloserW` and the
watchable store `isWatchableStore`, the store's backend `E.γ.kb = some d` and watch flag. (The
mvcc merge, 2026-11-06: the KV's model, `kvModel`.)
`OpenSnapshotBackend` opens the new backend, `ci.SetBackend` swaps the consistent index's (the
protocol's names move to `futPhys π0 γB`), the KV, the lessor, the alarm and auth stores and the
cluster recover from it, `s.be` is swapped under `bemu`, the old backend is closed in a goroutine
(with its stop channels and the constructors' half of its open token, W7, and the readers' and the
monitor's shares the swap gathers), the transport's peers are removed and the members re-added
(W8), and `NewUberApplier` rebuilds the applier: `srvSnapApplied`. Named premises (S-j1's to
discharge): the image's facts (`hmeta`, `hxA`, `hst`, `hnl`, `hlease`, `hlp`, `halarm`,
`hmemb`, `himg`, `hA'`, `hAA'`, `hauthI`), the applied log's prefix and lease mode (`hpre0`, `hlmk`),
the server's auth mode (`hany`), the auth store's `Recover` facts
(`snapAuthResM`), the members' directory (`membersDirOk` of the image's members; until 2026-12-11 the
persistent `srvMembersDir`) (until J8a-6, 2026-11-01, also `8·|ps|` reader
slots of the transport's `lgMu`), `NewUberApplier`'s fields and feature gate, the stores' contracts on
whichever backend (`alarmApplyOk`, `authApplyOkM`, `lessorApplyOk`, `clusterApplyOk`).

(F9, the user's decision of 2026-11-03: one spec over `E.authMode`; until 2026-11-03 also the
mode-off twin `specSnap`, this statement's `off` case) The mode-dependent parts are indexed by
`E.authMode`: the server's and the applier's rows (`isServerM`,
`srvApplyKVM` at the applied log's auth state), the rest model's buckets (`snapRestImgM`: on, all
but the auth ones), the image's auth facts (`snapAuthImgM`: off, `hauthb`; on, the auth buckets at
the state after the image's log `A'`), `Recover`'s facts (`snapAuthResM`: off,
`authRecoverOk`; on, the store's invariant at the server's `E.RD` with the snapshot clause
`authSchemaSnap`), the apply contract in the mode, the open share
(`srvOpenQ`). After: `srvSnapAppliedM` (on, the applier at the image's auth state).

With auth on, `srvApplyKVOn`'s auth part `authApplyResB (.on γa)` holds the fuel at a base, the
token's lifecycle and the hook clause (`authInstallPre`), which `Recover`'s glue needs and gives
back (P6.2; the plan note's findings 1 and 2).

(R2d'a swap batch 2, 2026-11-06, the restart form; review F1, the swap the user approved) The rest
buckets are at any image `r0` of `A`'s table (`srvRestRp E γr A r0`): inside a restart window the
apply thread's rest buckets are at the replay's image (`srvRestR`'s arm, `restReplay`), not the
model of the ghost log. `applySnapshot` reads the old image only through `E.RO` and drops it. At
`r0` the model of `A` this is the statement before the swap (`srvRestRp_model`, a first start's). 
(P10's start mode, M6b-6, d4-hSC 2026-12-11, #92 7608759900: the mode `lent` the first binder) At `none`, the plain
member's statement above (`rfl`: every caller before P10 passes `none`). At `some L`, a crash-mode (lent) member's
(`SrvLentMode.lean`): the snapshot install over the data store's live-install updates (liveinst T1,
`robust/DataLive.lean`), at any instances of the backend's assumptions and the file extension. Go (fork 94728676f):
`OpenSnapshotBackend` (server.go:1080) renames `<j>.snap.db` onto `db` (backend.go:71), syncs the directory (:75) and
opens the new backend (:78); `SetBackend` (server.go:1092); the stores recover; `s.be = newbe` (:1115); `Release`
(:1123); `go oldbe.Close()` (:1151-1158, not awaited). Changed from the plain arm: binders: no server removal counter
(`γd γt img nt hnt`); the data store `S` (`SrvStore`, data-r5 lead 13), the old backend's inode `i0` and directory `J`;
the client's index reader `hIM`, the store's install law; pre: the store's ticket in flight `S.Tkn` and its snapshot directory in
place of `snapHeld … D (monoNatAuthOwn γt 1 nt)` and `snapDirInvH … img (snapRmM γt)`; `bPathQ … srvRowShare J` in
place of `bPath`; the old backend's stop channels at the crash mode
`srvStopChansM (some i0)`; post: `srvSnapAppliedCrash` (the new backend at the crash mode at its inode, the path's
share, the store's ticket `S.Tk` back at the image's index) in place of `srvSnapAppliedM`. -/
abbrev EtcdServer.applySnapshot.specSnapM (lent : Option (SrvLent GF) := none)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    -- (2026-12-14, ledger "Agreement-only snapshot arm") the apply thread's share of `cur`, in the crash arm only
    (qo : Option Qp := none)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    -- (ledger "W02 selected member guarantee: the install obligation as a parameter") what the crash arm knows of the
    -- store `S` beyond its equations (the member guarantee's `memOkSI Inst`): its static install law for the ordinary
    -- member; a selected owner, whose install changes the ticket and is paid here, passes the store's identity
    (Inst : SrvStore GF → Prop := SrvStore.install.law)
    -- (D1, 2026-12-14; ledger "Amendment D1 specSnapM") the server's CI pair predicate and hook predicate at its cluster,
    -- the batch-lock data family of a generation indexed by its tag, the incoming generation's tag, and the reloaded
    -- pair's raft-term certificate. The old generation is at `TMt cl tag0`, the new one at
    -- `TMt cl (some (uint.nat j))`, `j` the snapshot's `Metadata.Index` (codex-1's ruling). Defaults: `srvCIP`,
    -- `hookSpec`, `metaTMR cl` at every tag, `none`, `True`. What the proof uses of them is the walk's laws, on the
    -- proof theorems (`applySnapshot.wp_proof_snapM`, `wp_proof_snapCrash`), not here.
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    (RtC : Cluster → w64 → w64 → IProp GF := fun _ _ _ => iprop(True))
    -- The crash arm transfers the selected apply resources across backend replacement.
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family") the crash arm's stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  -- (M6b-6, hoisted from both arms' binders after `γp`) `OpenSnapshotBackend`'s receipt bound (`backend.New`'s)
  receiptBound GF ≤ 2 ^ 60 →
  match lent with
  | none =>
      ∀
        (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
        (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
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
        (hRO : srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))))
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
        -- item's lease is in `Recover`'s live set (`store.Restore.spec`'s premise). (#90, ledger 2026-12-08, "real
        -- auth-off leased transactions") In either auth mode: with auth off too, since the auth-off log admits
        -- leased writes at the revocable mode (until then `LogNoLease` with auth off).
        (hnl : snapImageLeasesOk E γr A')
        (hbr : mvcc.bridgeParams d.P)
        -- (the lease-revoke plan, 2026-10-31) the `Lease` bucket in the table, tracked, no hook keys
        -- (the boot backend's, `bootOk`; the new backend's parameters are the old one's)
        (hlp : mvcc.leaseParams d.P)
        (γp : WTNames)
        (stp : Loc) (γd γt : GName) (img : w64 → backend.Data → IProp GF) (nt : Nat)
        (hnt : nt ≤ uint.nat sv.Metadata'.Index' + 1)
        (halarm : (backend.rbData d.P D).lookup go!"alarm" = some (alarmBk (kvAlarms γr.kv.c0 A')) ∧
      CorruptionCheck.noSpaceOnly (kvAlarms γr.kv.c0 A'))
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
        -- (k0, ledger 2026-12-12, (a′); until then B6′, the image's members `r0`'s by id and peer URLs) the image's
        -- members' peer URLs the boot members' (the cluster's lock's `U`, `srvObjsOn`'s), and at most `2^62` of them:
        -- `RaftCluster.Recover.spec`'s premises (its named limit: static membership)
        (hurl : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot)) memI)
        (hmsz : GMap.size memI ≤ 2 ^ 62)
        -- (#84 (ii), 2026-12-05) the image's members voters: `RaftCluster.Recover.spec`'s premise (the image is
        -- the rest model's at a committed log, `committed_voters`)
        (hvoters : membership.allVoters memI)
        -- (#102 item 11, 2026-12-22) the image keeps the cluster version (`Recover.spec`'s `clusterVerTie`)
        (hverk : apply.clusterVerIn r0.bk → apply.clusterVerIn (backend.rbData d.P D))
        (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) (dir : w64 → List GoString)
        (ps : List w64) (idm : w64)
        (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
        (hlid : c.lid = idm)
        (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
        -- (S8d's named premise, S-j1's) at the snapshot's entries `A'`: the rest model after them is
        -- the image's rest buckets, with the `lease` and `alarm` buckets set to empty (the rest model
        -- holds neither: their contents are the lessor's and the alarm store's), and the decoded members
        -- (the lease-expiry plan's S2–S4, review r1 F1, 2026-11-05) in either auth mode, the image's log
        -- extends the applied one (until then the `on` arm's alone, `snapAuthImgM`)
        (hAA' : A <+: A')
        -- (d6 round (B) B2, Finding 13; PROPOSED, pending E) the image's committed log ends at the snapshot's index (the
        -- snapshot's facts' `len`): the server's link re-forms at it after the restore; (the claim tie's ghost, ledger
        -- 2026-12-07) also `loadLeaseClaim`'s pin of the new backend's claim
        (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
        -- (claim tie step 4, A3, ledger 2026-12-08) the image's claim key's number the claim of its log (`dbImage`'s):
        -- the claim `loadLeaseClaim` loads from the new backend
        (hcl : (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A' ∧ mvcc.svKeyOk D))
        (hA' : snapRestImgM γr d.P D A' ∧
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
        -- (k0, ledger 2026-12-12) the snapshot's entries hold the boot log, so the apply thread's recovered members
        -- are the model's whatever its start index (`restModelAt_catch`: `applyAll` discharges it)
        (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
          restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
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
           -- (D1 (b)) the reloaded pair's raft-term certificate (default `True`)
           □ RtC γr.raft.raft.cl sv.Metadata'.Index' rt ∗
           isServerM s γ ci TM E ρ γr (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0) ∗
           taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
           -- (sweep repairs 1, W2) the first receive's payload: the storage's WAL records at or
           -- above the snapshot's index (what `Release` takes)
           -- (wal-link L3, 2026-11-19: until then `walBaseLb (storage.walOf st) i`) the snapshot's WAL record
           taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
             (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index') iprop(True) ∗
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
           -- (wal-link L2, T1) the file taken from the directory with the removal counter sealed in
           storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') sv.Metadata'.Index') D (monoNatAuthOwn γt 1 nt) ∗
           backend.bPath d.γB.db (config.backendPathOf cfg.DataDir') ∗ srvDfOff E.γbe ∗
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
           rnSnapInv γw.node γw.id (config.snapDirOf cfg.DataDir') γd img (snapRmM γt) ∗
           srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al CorruptionCheck.noSpaceOnly ∗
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
           -- (2026-12-11, `notes/specs-only/ledger.md`, "`bootClusterRows.spec` …": until then the persistent
           -- `srvMembersDir cl ps dir`, false) the image's members `memI` (`Recover`'s) the directory's
           ⌜membersDirOk memI ps dir⌝ ∗
           epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
           srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
           srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
           srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
           -- (review R1's F1, decision 5) the apply thread's quarter
           srvStopChans γr.raft.raft.cl γ d (TMt γr.raft.raft.cl tag0) ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
           -- (F9) the auth store's `Recover` facts by the mode (`off`: `authRecoverOk`; `on`, Q2's
           -- candidate (ii): the store's invariant at the server's `E.RD` with the snapshot clause,
           -- and the image's committed log)
           snapAuthResM E.authMode s ast E.RD γr A' ∗
           -- (S8d's named premises, S-j1's: `NewServer`'s contracts of the stores on whichever backend)
           alarmApplyOk al CorruptionCheck.noSpaceOnly ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
           lease.lessorCfg lp ∗
           -- (#90 pg57 (3), ledger 2026-12-11 pg57) the lessor's minimum TTL, the cluster's (`srvSnapRO`'s at `E.mt`,
           -- `srvLpFix`), for the new applier's `isApplyLessor`
           lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
           (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
           -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of
           -- a backend the apply thread opens at the protocol's names `π` over an image whose meta keys
           -- are `π.m0`, from its fresh keys and payment rights (until then of any backend at any names
           -- with `π.m0` the snapshot's, false); (keepfix (c), S2) `srvMetaSnap`'s text, at `metaTMR`; (D1) at the new
           -- generation's family `TMt cl (some (uint.nat j))`
           □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
             ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
             backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
             backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
             ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
               backend.isBackend γB P W
                 (batchLockInv (γ.withPh π) (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) π γB P Ir' Q')) b -∗
               metaSlot γB P b -∗
               applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
                 go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) }}
          (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
            (Val #ap))
        {{ RET #(); ciRaftTerm γ.ci rt ∗ srvSnapAppliedM s ep sv γ ci E ρ γr k0 d A' ss (config.backendPathOf cfg.DataDir') γt γn t c rs idm lp al ast cl
            (CIPc γr.raft.raft.cl) HkS (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
          notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ rnWalTokA γw (srvRAddr s) q }}
  | some L =>
    ∀ [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
        [HasExt Fs.fsExt],
      ∀
        (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
        (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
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
        (hRO : srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))))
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
        -- item's lease is in `Recover`'s live set (`store.Restore.spec`'s premise). (#90, ledger 2026-12-08, "real
        -- auth-off leased transactions") In either auth mode: with auth off too, since the auth-off log admits
        -- leased writes at the revocable mode (until then `LogNoLease` with auth off).
        (hnl : snapImageLeasesOk E γr A')
        (hbr : mvcc.bridgeParams d.P)
        -- (the lease-revoke plan, 2026-10-31) the `Lease` bucket in the table, tracked, no hook keys
        -- (the boot backend's, `bootOk`; the new backend's parameters are the old one's)
        (hlp : mvcc.leaseParams d.P)
        (γp : WTNames)
        (stp : Loc)
        -- (M6b-6, crash mode) the data store `S`, the old backend's inode `i0` in the directory
        -- `J` (the store's view `(.run true, J, i0)`, code's share of the path's claim at `J`)
        -- (data-r5 lead 13, ledger 2026-12-13) the member's data store over its interface (`SrvStore`): at the server's
        -- data directory, its WAL receipt the mode's, its commit obligation met at the cluster, its install law
        (S : SrvStore GF) (i0 J : Fs.Ino)
        -- (M6b-6) the client's index reader is the meta bucket's consistent index (`dataLive_ren`'s `hjD` at the image;
        -- at the member `dataClAt`, `metaIdxOf_encMeta`; `DataRestartOpen.dataRen_step`'s `hIM`)
        (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → S.idx D' = uint.nat m.1)
        (hSdd : S.dd = cfg.DataDir') (hCb : L.Cb = S.Cb) (hic : S.icLaw γr.raft.raft.cl) (hinst : Inst S)
        -- (M6b-6) the database syncing: the crash-mode open's (`newFileM`'s crash arm; bbolt's crash-mode `Open`), as at the
        -- member's boot (`bootstrap.spec`'s premise)
        (hnf : cfg.UnsafeNoFsync' = false)
        (halarm : (backend.rbData d.P D).lookup go!"alarm" = some (alarmBk (kvAlarms γr.kv.c0 A')) ∧
      CorruptionCheck.noSpaceOnly (kvAlarms γr.kv.c0 A'))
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
        -- (k0, ledger 2026-12-12, (a′); until then B6′, the image's members `r0`'s by id and peer URLs) the image's
        -- members' peer URLs the boot members' (the cluster's lock's `U`, `srvObjsOn`'s), and at most `2^62` of them:
        -- `RaftCluster.Recover.spec`'s premises (its named limit: static membership)
        (hurl : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot)) memI)
        (hmsz : GMap.size memI ≤ 2 ^ 62)
        -- (#84 (ii), 2026-12-05) the image's members voters: `RaftCluster.Recover.spec`'s premise (the image is
        -- the rest model's at a committed log, `committed_voters`)
        (hvoters : membership.allVoters memI)
        -- (#102 item 11, 2026-12-22) the image keeps the cluster version (`Recover.spec`'s `clusterVerTie`)
        (hverk : apply.clusterVerIn r0.bk → apply.clusterVerIn (backend.rbData d.P D))
        (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) (dir : w64 → List GoString)
        (ps : List w64) (idm : w64)
        (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
        (hlid : c.lid = idm)
        (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
        -- (S8d's named premise, S-j1's) at the snapshot's entries `A'`: the rest model after them is
        -- the image's rest buckets, with the `lease` and `alarm` buckets set to empty (the rest model
        -- holds neither: their contents are the lessor's and the alarm store's), and the decoded members
        -- (the lease-expiry plan's S2–S4, review r1 F1, 2026-11-05) in either auth mode, the image's log
        -- extends the applied one (until then the `on` arm's alone, `snapAuthImgM`)
        (hAA' : A <+: A')
        -- (d6 round (B) B2, Finding 13; PROPOSED, pending E) the image's committed log ends at the snapshot's index (the
        -- snapshot's facts' `len`): the server's link re-forms at it after the restore; (the claim tie's ghost, ledger
        -- 2026-12-07) also `loadLeaseClaim`'s pin of the new backend's claim
        (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
        -- (claim tie step 4, A3, ledger 2026-12-08) the image's claim key's number the claim of its log (`dbImage`'s):
        -- the claim `loadLeaseClaim` loads from the new backend
        (hcl : (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A' ∧ mvcc.svKeyOk D))
        (hA' : snapRestImgM γr d.P D A' ∧
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
        -- (k0, ledger 2026-12-12) the snapshot's entries hold the boot log, so the apply thread's recovered members
        -- are the model's whatever its start index (`restModelAt_catch`: `applyAll` discharges it)
        (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
          restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
        -- (the lease-expiry plan's S2–S4, 2026-11-05: until then the bucket empty, at a cluster that
        -- grants none) the image's lease bucket the records of its log's live leases
        (hlease : imageLeasesAtM γr d.P D A')
        -- (the lease-expiry plan's S2–S4, Probe 4, DRAFT 2026-11-05) the applied log after an empty
        -- prefix (`applyAll`'s raft names) and the KV names' lease mode the environment's
        -- (`srvSnapRO`'s): what the granting walk's table lemmas take (`ImageLeases.lean`)
        (hpre0 : γr.raft.pre = []) (hstart : γr.raft.ai0 = W64 0) (hlmk : E.lm = γr.kv.lm)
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
           -- (D1 (b)) the reloaded pair's raft-term certificate (default `True`)
           □ RtC γr.raft.raft.cl sv.Metadata'.Index' rt ∗
           isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl)
             (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0) (TMh := TMht γr.raft.raft.cl tag0) ∗
           taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
           -- (sweep repairs 1, W2) the first receive's payload: the storage's WAL records at or
           -- above the snapshot's index (what `Release` takes)
           -- (wal-link L3, 2026-11-19: until then `walBaseLb (storage.walOf st) i`) the snapshot's WAL record
           taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
             (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index') iprop(True) ∗
           rnWalTokA γw (srvRAddr s) q L.Own L.Cb L.Hn ∗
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
           -- ticket in flight, the image's certificate at `D` (D26: the ticket at `D`), the store's snapshot directory), code's share
           -- `srvRowShare` of the backend path's claim at `J` (the store's body holds the other half, `dataDbNameV`), and
           -- the client's payload at the image (`dataLive_ren`'s `cl.KBc Ds Ds`, D-T1.5: built by the caller)
           -- (data-r5 lead 13) the store's ticket in flight (`SrvStore.take.law`'s output) and its snapshot directory
           -- (what `Release` takes); the install's commit law is `S.install.law`'s at `S.icLaw`
           S.Tkn i0 J sv.Metadata'.Index' D ∗
           (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') sv.Metadata'.Index')
             (1 : Qp).half js (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
           □ rnSnapInv γw.node γw.id (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm ∗
           backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J ∗ srvDfOff E.γbe ∗
           (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
           -- (sweep repairs 1, B4) `ETCD_VERIFY` off (`OpenSnapshotBackend`'s `openPre`)
           ⌜EtcdVerifyOff (GF := GF)⌝ ∗
           storage.isBackendHooks hk
             ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
           applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
           srvApplyKVM s E ρ.wait γ ρ.lw x (kvAuth γr.kv A) (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvRestRpM E γr A r0 ∗
           -- (S2–S4, review r1 F1) in either auth mode, the image's log committed (until then the `on`
           -- arm's alone, `snapAuthResM`)
           srvRLogLb γr.raft A' ∗
           lease.lessorGuard (mvccLeases E.γ) (srvGrantGuard γr.kv.lg γr.kv.au) ∗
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
           srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al CorruptionCheck.noSpaceOnly ∗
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
           -- (2026-12-11, `notes/specs-only/ledger.md`, "`bootClusterRows.spec` …": until then the persistent
           -- `srvMembersDir cl ps dir`, false) the image's members `memI` (`Recover`'s) the directory's
           ⌜membersDirOk memI ps dir⌝ ∗
           epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
           srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
           srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
           srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
           -- (review R1's F1, decision 5) the apply thread's quarter
           -- (M6b-6) the old backend at the crash mode, at its inode `i0`
           srvStopChansM (some i0) γr.raft.raft.cl γ d (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0) ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
           -- (F9) the auth store's `Recover` facts by the mode (`off`: `authRecoverOk`; `on`, Q2's
           -- candidate (ii): the store's invariant at the server's `E.RD` with the snapshot clause,
           -- and the image's committed log)
           snapAuthResM E.authMode s ast E.RD γr A' ∗
           -- (S8d's named premises, S-j1's: `NewServer`'s contracts of the stores on whichever backend)
           alarmApplyOk al CorruptionCheck.noSpaceOnly ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
           lease.lessorCfg lp ∗
           -- (#90 pg57 (3), ledger 2026-12-11 pg57) the lessor's minimum TTL, the cluster's (`srvSnapRO`'s at `E.mt`,
           -- `srvLpFix`), for the new applier's `isApplyLessor`
           lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
           (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
           -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of
           -- a backend the apply thread opens at the protocol's names `π` over an image whose meta keys
           -- are `π.m0`, from its fresh keys and payment rights (until then of any backend at any names
           -- with `π.m0` the snapshot's, false); (keepfix (c), S2) `srvMetaSnap`'s text, at `metaTMR`; (D1) at the new
           -- generation's family `TMt cl (some (uint.nat j))`
           □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
             ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
             backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
             backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
             ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
               backend.isBackend γB P W
                 (batchLockInv (γ.withPh π) (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) π γB P Ir' Q')) b -∗
               metaSlot γB P b -∗
               applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
                 go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) }}
          (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
            (Val #ap))
        {{ RET #(); ciRaftTerm γ.ci rt ∗ srvSnapAppliedCrash s ep sv γ ci E ρ γr k0 d A' cfg.DataDir' S γn t c idm lp al ast cl (links γr k0 ρ.lw) qo prs
            (CIPc γr.raft.raft.cl) HkS (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) be Chan
            (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
          notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ rnWalTokA γw (srvRAddr s) q L.Own L.Cb L.Hn }}

/-- **`applySnapshot`'s spec** (J8b, 2026-11-01): the cases, the empty snapshot (`specEmpty`), a
non-empty one in the server's auth mode (`specSnapM`; until 2026-11-03 the mode-off `specSnap`), for
the link. (From 2026-11-24 to 2026-11-27 also `specKeep`, the fork's keep guard, since reverted.) -/
abbrev EtcdServer.applySnapshot.spec : Prop :=
  EtcdServer.applySnapshot.specEmpty (GF := GF) (hG := hG) ∧
    EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) none

end spec

end EtcdGrove
end Perennial
