
/-
`s.applyAll(ep, ap)` (`server.go`): the apply loop's step. Lean-first (no Rocq counterpart); the request path's unit 4b
(2026-10-13).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTake
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NotifyC2
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyTripKit

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.applyAll(ep, ap)` on a batch of entries** (the auth component's stage 2, 2026-11-04: one
statement in both auth modes, over the component `C`, the environment's): the server's view, the
applier row and the model in the component (`isServerC`, `srvApplyKVC` at the model's auth state
`sa`, `kvAppliedM`), the entries' shapes in the mode (`logShapeM`) (until auth-lease S3c,
2026-11-15, also the lessor finding no lease with auth on, `acLessor`), the rights to issue tokens at the consistent index (`acTok`) and the
receipts' bound (strict M1, 2026-11-06: in both modes). **At a restart point** (R2d'a swap batch 3, 2026-11-06: until then
the first-start form, now the instance at `rp = RestartPt.first`; the restart form was `RunR.lean`'s
`applyAll.specBatchR`): `server.go:984-1030` at the pin `673da07c8` (`applySnapshot`,
`applyEntries`, the read-index notification, the snapshot trigger and the merged snapshot's receive)
with the ghost rows at `ghostOf rp` (`RestReplay.lean`): the applied index `g`/`g'` the ghost's, the
consistent index equal to it at the start (the window's `ciJ`), the KV model, `epCsAt`, the view and
`srvApRes` at the ghost log, the rest buckets `srvRestR` and the kv side's batch `kvBatchR`. (restart3
A1, 2026-11-15) No window row: the fork's merge defers a merged snapshot inside the window
(`ep.appliedi < ConsistentIndex()`, reporting it failed, D-A0-1), so the merge happens only past it; until
then `winNoMergedSendR` over a borrowed `T` and the raft node's bag `srvSnapBagN` excluded the in-window
merge (false of Go at a restarted leader). Go's rows (`ep.appliedi`, `loopOk`, the snapshot
state, the frozen terms, `dvRes`) at Go's log `A`. A first start (`rp = RestartPt.first`, `g = ai`) is
the old text: `ghostOf_first`, `srvRestR_first`, `kvBatchR_first` (at `ai0 = 0`). -/
abbrev EtcdServer.applyAll.specBatch (lent : Option (SrvLent GF) := none)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (I-L; option (b) C1, 2026-12-14) the server's CI predicate, the commit hook's triple and its hook predicate
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (I-L; D1b, 2026-12-14; ledger) the server's batch-lock data family (`isServerM`'s `TMs`)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family (framed by the batch)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (C : AuthC) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (b : GoInterface) (ep ap : Loc) (es : GoSlice)
    (ents : List Loc) (ms : List EntryModel) (f0 : w64) (rac nc : GoChan) (st : ApplyState)
    (ai at0 a t : w64) (cs : Loc) (x : apply.ApplyKV) (sa : auth.AuthState) (A : List EntryModel)
    (mst : Loc) (γs : MemStorNames) (γp : WTNames) (dv : Option NodeH) (γnc : NotifyNames)
    (w : Nat) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat) (rp : RestartPt) (g : w64)
    (rtm : w64),
  -- (keepfix (c) step 1, sub-goal 2) the raft term mirror after the batch's `SetRaftTerm` (`server.go:991-993`,
  -- run when the batch has entries) not 0 when an entry is applied
  (unapplied ai ms = [] ∨ rtMax rtm rt ≠ W64 0) →
  -- (I-L; D67 layer 4b, lead 9) `ci.be` is the server's backend (`srvBeTie`): the post-lock hook's lent read
  srvBeTie E b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- (keepfix (c) step 1) the apply thread's mirror of the raft term field
      ciRaftTerm γ.ci rtm ∗
      -- the component the environment's, and the batch's premises (`specBatchOff`'s, the shapes in
      -- the mode, `logShapeM`)
      -- (strict M1, 2026-11-06; merge of `lean`) the receipts' bound in both modes, in place of
      -- `acReceiptOk C` (`applyEntries`': the log's smallness comes from the writer's receipt,
      -- `srvApplyKV_small`)
      ⌜E.authMode = C.mode ∧ receiptBound GF ≤ 2 ^ 48 ∧
        (ms = [] ∨ (entriesFrom f0 ms ∧ uint.Z f0 ≤ uint.Z ai + 1)) ∧ uint.Z ai + 1 < 2 ^ 64 ∧
        loopOk γ st ai ∧ logShapeM E.lm (unapplied ai ms) ∧ logPutsOk (unapplied ai ms) ∧
        dvOk ρ.raft γr.kv.c0 dv (ciEff γ st.k) (g + 1) (unapplied ai ms) ∧
        uint.Z ai = A.length ∧ lastTermIs A at0 ∧
        storage.diskOk ∧ uint.Z g ≤ uint.Z (ciEff γ st.k) ∧
        uint.Z (ciEff γ st.k) ≤ uint.Z g ∧ uint.Z g = uint.Z γr.raft.ai0 + (ghostOf rp A).length ∧ γn.node = γr.raft.raft ∧ γr.raft.pre = [] ∧
        (A ++ unapplied ai ms).length = n ∧ γn.snap0 ≤ n ∧ γn.a0 = rp.A₀ ∧
        -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode, the applied
        -- index within the write tokens taken (`snapshotIfNeededAndCompactRaftLog`'s)
        (clusterNoSnap γr.raft.raft.cl → uint.nat ai ≤ w)⌝ ∗
      isServerC C s γ ci TM E ρ γr (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIPc γr.raft.raft.cl) HkS (TMsc γr.raft.raft.cl)
        (TMsch γr.raft.raft.cl) ∗ isServerApplyAll s γr ∗ batchWaitOk ρ E ms ∗
      taEntriesAddr ap ↦□ es ∗ taRaftAdvancedCAddr ap ↦□ rac ∗
      -- (D19i part 1) closed once raft advanced past the batch: (2026-10-30, the repair) the
      -- the node's (on the storage of key `nk`) applied index past it (`nodeAppliedLb`, `Compact`'s `J.B`; until then the
      -- storage's floor)
      rnAdvChan rac (letI := srvStor (GF := GF) ρ.raft.raft
        iprop(nodeAppliedLb ρ.raft.raft.cl nk
          (max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat ∗ nodeCommitLb ρ.raft.raft.cl nk
          (max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat ∗
          -- (2026-10-30, the repair) the batch's entries frozen (`CreateSnapshot`'s)
          srvFrozenRange γs (uint.nat ai + 1)
            ((max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat + 1) ∗
          -- (2026-10-31, the snapshot track: #11's S3) with their terms
          srvFrozenTerms γs 1 (A ++ unapplied ai ms) ∗
          -- (2026-11-03, R2b-1 stage 5) the batch's log handed at its WAL `Save`
          rnWalHanded γn (max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat)) ∗
          taSnapshotAddr ap ↦□ (null : Loc) ∗
      -- (D43 M3) `notifyc`: the receive deposits the view after the batch (`NotifyC.lean`)
      taNotifycAddr ap ↦□ nc ∗ isNotify γnc nc (dvView ρ.raft γn.k0 dv (ghostOf rp (A ++ unapplied ai ms))) ∗
      notifyRcv γnc ∗ es ↦*□ ents ∗ entriesAt ents ms ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗ epCsAt ρ.raft γn.k0 (ghostOf rp A) cs ∗
      srvSnapState s ep mst γs ai (W64 0) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗
      srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗ srvLeaseConfInv ρ.kv s ∗ srvApplyKVC C s E ρ.wait γ ρ.lw x sa (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗
      appliedLogAt γr g x.log ∗ batchCommittedIdx γr ms ∗ srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗
      kvAppliedM γr.raft γr.kv (ghostOf rp A) x sa ∗ srvRestRM E γr k0 rp A ∗
      kvBatchR γr (ciEff γ st.k) ai rp A (unapplied ai ms) ∗
      dvView ρ.raft γn.k0 dv (ghostOf rp A) ∗ dvRes s ρ.raft dv (A ++ unapplied ai ms) ∗
      srvApRes s γr k0 (ghostOf rp A) ∗
      -- (2026-10-30, the repair) with a view, the apply side's half of the running token
      (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
      -- (2026-10-31, #11) what the snapshot takes: the disk snapshot's storage, the server's KV over
      -- the store, the storage's invariant at the storage key `nk`, the apply side's half of the WAL token
      srvSnapDisk s γr ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
      (letI : MemStorReg GF := ⟨γr.raft.raft.reg⟩; srvAttachedMem mst γs γr.raft.raft.cl nk γr.cursor γn.nl γn.snap0) ∗
      srvWalAt lent γn s q γr ∗
      -- (2026-10-31, S1) the batch's raft term `rt` (`apply.raftTerm`, the merge's guard), good for
      -- the log (`rnRtOk`: `0`, or a term committed through at least `n`)
      taRaftTermAddr ap ↦□ rt ∗ taReplayBatch ap γn rt n ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayCfg ep γr.raft rp.A₀.length A.length ∗
      -- (D22 J1b, 2026-10-31; the user's decision) what each snapshot install takes and gives back
      -- (`srvSnapOwn`), passed through the batch; (restart S6, CP2 route (C), 2026-11-13) at the
      -- ghost applied index `g` (until then Go's `ai`)
      -- (ledger "Amendment D1 run loop") with its stop channels at the batch lock's family `TMsc`
      srvSnapOwnL lent s ci E γr γ g (TMsc γr.raft.raft.cl) (TMsch γr.raft.raft.cl) ∗
      -- the rights to issue tokens at the consistent index
      acTok γr.raft C (ciEff γ st.k) ∗
      -- (AR-9, 2026-12-02) the consistent index's load supply, beside `loopOk` (`applyEntries`')
      -- (I-L; option (b) C1, 2026-12-14) at the mirror `rtm` (`ciLoadSupC`: unloaded, the boot pair's CI predicate),
      -- and the triples' kit (`ciTripKit`: the supply at the mirror after the batch's `SetRaftTerm`, up to the
      -- committed bound `rnRtOk` gives, the run loop's from `rnMirrorA0`)
      ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st rtm ∗
      ciTripKit (Tripc γr.raft.raft.cl) γr.raft.raft.cl γn rtm ∗
      -- and the CI predicate's raise kit (`ciRaiseKit`: `SetRaftTerm`'s move of the mirror)
      ciRaiseKit (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
      (Val #ap))
  {{ RET #();
      -- (D22 receiver epochs, S7f, 2026-10-23) the apply thread's backend after the batch: the
      -- protocol's names `γ'` and the environment `E'` at some backend's (`beSucc`), with the
      -- server's view at them (`applySnapshot` moves the backend; without a snapshot they are
      -- `γ`, `TM`, `E`, `b`)
      ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
        (st' : ApplyState) (ai' at' a' t' : w64) (cs' : Loc) (g' : w64),
        ⌜beSucc γ E γ' E'⌝ ∗
        -- (keepfix (c) step 1) the mirror after `SetRaftTerm` (none for an empty batch)
        ciRaftTerm γ'.ci (if ms.isEmpty then rtm else rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayCfg ep γr.raft rp.A₀.length (A ++ unapplied ai ms).length ∗ (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗ isServerC C s γ' ci TM' E' ρ γr (links γr k0 ρ.lw) (prs γr k0 γ'.ph.ls) (CIPc γr.raft.raft.cl) HkS (TMsc γr.raft.raft.cl) (TMsch γr.raft.raft.cl) ∗ srvApRes s γr k0 (ghostOf rp (A ++ unapplied ai ms)) ∗
        epAppliedIAddr ep ↦ ai' ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs' ∗
        epCsAt ρ.raft γn.k0 (ghostOf rp (A ++ unapplied ai ms)) cs' ∗
        srvSnapState s ep mst γs ai' (W64 0) ∗ applyThreadOpt γ' qo st' ∗ acTok γr.raft C (ciEff γ' st'.k) ∗ applyBackend γ' ci b' ∗ ⌜srvBeTie E' b'⌝ ∗ ciApplying ci a' t' ∗
        srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗ srvAppliedOwn γr g' ∗ appliedAtLeast γr g' ∗
        srvWTTaken γp.cnt (w + (unapplied ai ms).length) ∗
        (∃ (x' : apply.ApplyKV) (sa' : auth.AuthState), srvApplyKVC C s E' ρ.wait γ' ρ.lw x' sa' (be s E' ρ.lw) (Chan γ' ρ.lw) ∗
          ⌜entriesStep (ciEff γ st.k) (srvClaimsM γr A) (unapplied ai ms) x x'⌝ ∗ appliedLogAt γr g' x'.log ∗
          kvAppliedM γr.raft γr.kv (ghostOf rp (A ++ unapplied ai ms)) x' sa' ∗
          srvRestRM E' γr k0 rp (A ++ unapplied ai ms)) ∗
        (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent) ∗
        -- (D22 J1b) the snapshot resources, at the batch's end (route (C): at the ghost index `g'`)
        srvSnapOwnL lent s ci E' γr γ' g' (TMsc γr.raft.raft.cl) (TMsch γr.raft.raft.cl) ∗
        ciLoadSupC (CIPc γr.raft.raft.cl γ'.reg γ'.dn) γr.raft.raft.cl γ' st' (if ms.isEmpty then rtm else rtMax rtm rt) ∗
        ⌜uint.Z g' = uint.Z γr.raft.ai0 + (ghostOf rp (A ++ unapplied ai ms)).length ∧ loopOk γ' st' ai' ∧
          uint.Z ai' = max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0) ∧
          (ciEff γ' st'.k = ciEff γ st.k ∨
            uint.Z (ciEff γ' st'.k) = max (uint.Z (ciEff γ st.k)) (uint.Z ai')) ∧
          -- (2026-10-31, the snapshot track: S1) the consistent index stays at least the applied one
          (uint.Z g ≤ uint.Z (ciEff γ st.k) → uint.Z g' ≤ uint.Z (ciEff γ' st'.k)) ∧
          -- (D22 S-h, 2026-10-20; S-0's amendment) the applied term: the last applied entry's
          termAfter at0 (unapplied ai ms) at'⌝ }}


/-- **`s.applyAll(ep, ap)` on a snapshot payload, in the server's auth mode** (2026-11-01, J8a-5,
step 5e; `rnApSnap`'s: `notes/snapshot-j8a-plan.md`, item 4), by the apply thread of a fresh cluster's member (the start
values of `NewServer.spec`: `γr.raft` the raft names with no prefix, the KV's start; either compaction
mode since M2's item 15, stage C):
the snapshot `sv` at the index `i` past the applied index `ai` (below `2^61`, at least the boot
log), certified (`snapshotCert`), in the member's snapshot directory (`nodeSnapLocal`, the member
`nid` the server's), with no entries, its two-receive `notifyc` and `raftAdvancedC` (the node's
applied index at `i`, the storage's snapshot frozen there). `applySnapshot` installs it
(`applySnapshot.specSnapM`, over the snapshot path's resources `srvSnapOwn` and the apply thread's
`srvApRes`), `applyEntries` returns at once, `applyWait.Trigger(i)` releases the waiters through
`i` (`applied_jump`), the two receives, `snapshotIfNeededAndCompactRaftLog` does nothing (disk =
memory = applied index), and a pending merged-snapshot request is served at `i`. After: `applyAll.spec`'s
post shape at the snapshot's backend (`beSucc`), the applied log the image's `A'` (committed,
`pre ++ A'` of length `i`, extending `A`; J8b ties it to raft's `cum`), the applied index and term
the snapshot's, the consistent index at `i`, `ep.confState` the snapshot's (the voters'), no write
token taken. Not here: the driver's view (`dv`; the caller frames its running token).

(F9) One spec over `E.authMode`, in place of the twin `specSnapOn` and of the mode-off
`applyAll.specSnap` (its `off` case, `applyAll.specSnap_of_M`, both deleted with the run swap, R2d'a
swap batch 5, 2026-11-07; the caller of `applySnapshot.specSnapM`): the server's, the applier's and
the KV's rows in the mode (`isServerM`/`srvApplyKVM`/
`kvAppliedM` at `E.authOn`, on at the applied log's auth state `sa`), the start's chain the mode's;
the store's snapshot clause, `srvAuthSnapOk`, is `srvSnapRO`'s gated row; after, at the image's auth
state. Read under `srvSnapRO`'s image certificate in the mode (review round 1's F5:
`srvSnapOwn`'s `srvSnapRO` holds `snapDirInvH … (srvImage γr.raft.raft)`, the mode-off certificate,
false of an auth-on cluster's images; in the merge `srvImageM` at the cluster's mode, `srvImageOn` in the
mode `on`, from which `snapRecv_imageOn` gives `specSnapM`'s `hauthI`/`hkI`), and under
`authApplyResB`'s redefinition as `specSnapM` is.

(R2d'a swap batch 2, 2026-11-06, the restart form; review F1, the swap the user approved) The
applied index split, as inside a restart window: Go's `ai` (`ep.appliedi`, `srvSnapState`) at most
the ghost index `g` (`srvAppliedOwn`, `appliedLogAt`, the ghost log `A` with `uint.Z g = |A|`; since
restart S6's CP2 route (C), 2026-11-13, also `srvSnapOwn`'s removal counter, at most `g + 1`), the snapshot strictly above `g` (A8, derived since S1:
`rnRestartOk_winAbove`), the consistent index at most `g`, and the rest buckets at an image `r0`
whose members have the model's ids and peer URLs (`srvRestRp`;
inside the window the replay's, `restReplay_memPeers`; B6′, 2026-12-04: until then the ids only). The post is unchanged: past the snapshot
every index is its. At `g = ai`, `r0` the model of `A` (the members' premise by `rfl`, `srvRestRp_model`) it is
the statement before the swap (a first start's). 
(P10's start mode, M6b-6, d4-hSC 2026-12-11, #92 7608759900: the mode `lent` the first binder) At `none`, the plain
member's statement above (`rfl`: every caller before P10 passes `none`). At `some L`, a crash-mode (lent) member's
(`SrvLentMode.lean`): the snapshot path's
resources at the mode (`srvSnapOwnL (some L)`, piece 1's rows, the ticket `L.Tk`) in pre and post, the member's guarantee on
the mode (`L.Mem`: at the member its data store, `SrvLentAt`; the store's vocabulary is above this spec in the
import graph, `robust/` importing `SDRun`'s cone), and the snapshot above raft's restart commit (`γn.commit0 < i`: `rnRestartOk_winAbove`'s
first part, recorded at the `Ready`'s receive in `rnBusyS`, carried by `rnApSnap`). The proof takes the image out of the
store's snapshot directory by `dataLiveTake` (at the ticket's ceiling `x0 ≤ max commit0 g < i`), derives the image's
facts from its certificate as the plain path does from `snapDir_take`'s, builds the client's payload at the image (the
ticket's law), and calls `applySnapshot.specSnapM (some L)`. -/
abbrev EtcdServer.applyAll.specSnapM (lent : Option (SrvLent GF) := none)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (D1, 2026-12-14; ledger "Amendment D1 applyAll.specSnapM") `applySnapshot.specSnapM`'s five: the server's CI pair
    -- predicate and hook predicate at its cluster, the batch-lock data family of a generation by its tag, the incoming
    -- generation's tag, and the reloaded pair's raft-term certificate. The old generation (`isServerM`, the snapshot
    -- path's stop channels) at `TMt cl tag0`, the meta-snapshot clause and the post at `TMt cl (some (uint.nat j))`, `j`
    -- the snapshot's index; `SetRaftTerm` at `CIPc` through the raise kit `ciRaiseKit` (as `specBatch`'s, Amendment C3),
    -- the certificate `□ RtC cl j` at the mirror after it. Defaults `srvCIP`, `hookSpec`, `metaTMR cl` at every tag,
    -- `none`, `True`; the laws are on the proof theorems (`wp_proofSnapM`, `wp_proofSnapCrash`).
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    (RtC : Cluster → w64 → w64 → IProp GF := fun _ _ _ => iprop(True))
    -- The two jobs share the same families. Replacement returns them at the new names.
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  match lent with
  | none =>
      ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
        (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (b : GoInterface) (ep ap : Loc) (es : GoSlice) (sn : Loc)
        (sv : SnapshotM) (rac nc : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
        (x : apply.ApplyKV) (A : List EntryModel) (mst : Loc) (γs : MemStorNames) (γp : WTNames)
        (γnc : NotifyNames) (w : Nat) (nid : w64) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat)
        (sa : auth.AuthState)
        -- (R2d'a task 4; the swap, 2026-11-06) the ghost applied index `g` (Go's `ai` at most it) and the rest
        -- buckets' image `r0`
        (g : w64) (r0 : apply.RestM) (rtm : w64),
      -- (keepfix (c) step 1, sub-goal 2) the raft term mirror after the payload's `SetRaftTerm` not 0 (the
      -- reload stores the snapshot's pair at it)
      rtMax rtm rt ≠ W64 0 →
      -- (F9) a mode the server runs in (the convention: `EtcdServer__apply.lean:44`)
      E.authMode ≠ .any →
      -- the snapshot past the applied index, below `2^61`, at least the boot log
      -- (R2d'a task 4) Go's applied index at most the ghost one, the snapshot strictly above the ghost
      -- one (A8, derived since S1: `rnRestartOk_winAbove`)
      uint.Z ai ≤ uint.Z g → uint.Z g < uint.Z sv.Metadata'.Index' →
      uint.Z sv.Metadata'.Index' < 2 ^ 61 →
      (γr.raft.raft.boot.length : Int) ≤ uint.Z sv.Metadata'.Index' →
      -- the applied log `A` through `ai`, the consistent index at most the applied one
      uint.Z g = A.length → uint.Z (ciEff γ st.k) ≤ uint.Z g →
      -- (d6 round (B) B2, Finding 12's correction; PROPOSED, pending E) the processed-through index at most the ghost
      -- applied one (`run`'s `loopOk`), so at most the snapshot's (`applySnapshot.specSnapM`'s `hp`)
      uint.Z st.p ≤ uint.Z g →
      -- (R2d'a task 4) the image's members have the model's ids (`restReplay_memKeys`); (B6′, 2026-12-04,
      -- coordinator-E #50 7402647883) and their peer URLs (`restReplay_memPeers`), which `applySnapshot`
      -- passes to `RaftCluster.Recover.spec`
      (∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
        ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) →
      -- (#102 item 11, 2026-12-22) and the image's buckets the model's (`restReplay_bk`), for `applySnapshot`'s
      -- cluster version (`clusterVerIn`)
      r0.bk = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk →
      -- a fresh cluster's start (`snapRecv_image`'s), in either compaction mode (review R1's F7: a
      -- mode-on committed log has no compaction, `plainLogOn`, so its records are at `-1` in both)
      γr.raft = ⟨γr.raft.raft, [], W64 0⟩ → γr.kv.c0 = W64 0 →
      γr.kv.ch0 = apply.alarmChain E.authOn false false → γr.kv.log0 = [[], []] →
      -- (until the lease-expiry plan's S2–S4, 2026-11-05, also `γr.kv.lg = false`: a cluster that
      -- grants no lease, the lease-grant plan's D2 interim restriction)
      -- the batch's term good for a log at least the snapshot's (the merge's guard)
      γn.node = γr.raft.raft → uint.nat sv.Metadata'.Index' = n → γn.snap0 ≤ n →
      -- (auth-lease S4 item 7b F4) outside the cluster's no-snapshot mode (the payload's, `rnApSnap`): the
      -- snapshot path frees the lessor window
      ¬ clusterNoSnap γr.raft.raft.cl →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
          -- (keepfix (c) step 1) the apply thread's mirror of the raft term field
          ciRaftTerm γ.ci rtm ∗
          isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl)
            (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0) ∗ isServerApplyAll s γr ∗ srvMemberIDAddr s ↦□ nid ∗
          -- the payload (`rnApSnap`'s)
          taEntriesAddr ap ↦□ es ∗ es ↦*□ ([] : List Loc) ∗
          taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
          (letI := srvStor (GF := GF) γr.raft.raft; iprop(snapshotCert γr.raft.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
            nodeSnapLocal γr.raft.raft.cl nid sv.Metadata'.Index')) ∗
          -- (sweep repairs 1, W2) the first send's payload: the WAL's records at or above the
          -- snapshot's index (`rnApSnap`'s)
          taNotifycAddr ap ↦□ nc ∗
          isNotify2 γnc nc (rnSnapSent1 γn.wal γn.walK.γc sv.Metadata'.Index') iprop(True) ∗
          notifyRcvN γnc 0 ∗
          taRaftAdvancedCAddr ap ↦□ rac ∗
          rnAdvChan rac (letI := srvStor (GF := GF) ρ.raft.raft
            iprop(nodeAppliedLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
              nodeCommitLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
              srvFrozenAt γs (uint.nat sv.Metadata'.Index') ∗
              srvFrozenBelow γs (uint.nat sv.Metadata'.Index') ∗
              rnWalHanded γn (uint.nat sv.Metadata'.Index'))) ∗
          taRaftTermAddr ap ↦□ rt ∗ taReplayField ap ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
          -- the apply thread's resources, as `spec`'s
          epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
          srvSnapState s ep mst γs ai (W64 0) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
          ciApplying ci a t ∗ srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
          srvApplyKVM s E ρ.wait γ ρ.lw x sa (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
          srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ kvAppliedM γr.raft γr.kv A x sa ∗ srvRestRpM E γr A r0 ∗
          srvApRes s γr k0 A ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
          rnWalTokA γn (srvRAddr s) q ∗
          -- the snapshot path's resources (`srvSnapRO`'s configuration rebuild over
          -- `isServerApplyAll`'s two fields)
          -- (auth on: the store's invariant and snapshot clause are `srvSnapRO`'s row
          -- `authSnapKitM`); (restart S6, CP2 route (C)) at the ghost index `g`
          srvSnapOwn s ci E γr γ g (TMt γr.raft.raft.cl tag0) ∗
          -- (J8a-4's, 2026-11-01) `applySnapshot.specSnapM`'s meta reads of the backend it opens, at
          -- the apply names `γ` (`bootOk`'s `#HmetaSnap`, which `run` carries; keepfix (c), S2: `srvMetaSnap`'s
          -- text, at the lock resource `metaTMR` of the server's cluster)
          □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
            ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
            backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
            backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
            ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
              backend.isBackend γB P W
                (batchLockInv (γ.withPh π) (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) π γB P Ir' Q')) b -∗
              metaSlot γB P b -∗
              applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
          -- (D1, ledger "Amendment D1 applyAll.specSnapM") `SetRaftTerm`'s raise kit at `CIPc` (`specBatch`'s; at the
          -- default `ciRaiseKit_srv`) and the reloaded pair's raft-term certificate at the mirror after it (default `True`)
          ciRaiseKit (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm ∗
          □ RtC γr.raft.raft.cl sv.Metadata'.Index' (rtMax rtm rt) }}
        (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
          (Val #ap))
      {{ RET #();
          ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
            (st' : ApplyState) (A' : List EntryModel) (cs' : Loc),
            ⌜beSucc γ E γ' E'⌝ ∗
            -- (keepfix (c) step 1) the mirror after `SetRaftTerm`
            ciRaftTerm γ'.ci (rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ isServerM s γ' ci TM' E' ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ'.ph.ls)
              (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗ srvApRes s γr k0 A' ∗
            srvRLogLb γr.raft A' ∗
            epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
            epConfState ep cs' ∗ epCsAt ρ.raft γn.k0 A' cs' ∗
            srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) ∗ applyThreadOpt γ' qo st' ∗
            applyBackend γ' ci b' ∗ ⌜srvBeTie E' b'⌝ ∗ ciApplying ci a t ∗
            srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
            srvAppliedOwn γr sv.Metadata'.Index' ∗ appliedAtLeast γr sv.Metadata'.Index' ∗
            srvWTTaken γp.cnt w ∗
            (∃ x' : apply.ApplyKV, srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (be s E' ρ.lw) (Chan γ' ρ.lw) ∗
              appliedLogAt γr sv.Metadata'.Index' x'.log ∗
              kvAppliedM γr.raft γr.kv A' x' (kvAuth γr.kv A') ∗ srvRestM E' γr k0 A') ∗
            (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q ∗
            srvSnapOwn s ci E' γr γ' sv.Metadata'.Index' (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
            -- (AR-9, 2026-12-02) loaded (`loopOkL`: the swap's load, `snapSt`)
            ⌜loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
              A <+: A' ∧ (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' ∧
              lastTermIs A' sv.Metadata'.Term'⌝ }}
  | some L =>
      ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
        (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (b : GoInterface) (ep ap : Loc) (es : GoSlice) (sn : Loc)
        (sv : SnapshotM) (rac nc : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
        (x : apply.ApplyKV) (A : List EntryModel) (mst : Loc) (γs : MemStorNames) (γp : WTNames)
        (γnc : NotifyNames) (w : Nat) (nid : w64) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat)
        (sa : auth.AuthState)
        -- (R2d'a task 4; the swap, 2026-11-06) the ghost applied index `g` (Go's `ai` at most it) and the rest
        -- buckets' image `r0`
        (g : w64) (r0 : apply.RestM) (rtm : w64),
      -- (M6b-6) what the member guarantees of its mode (`L.Mem`: at the member, its data store `S`, `SrvLentAt`,
      -- `SnapLiveDefs.lean`: the ticket `srvLiveTkS`, the store's snapshot directory the member's in raft's snapshot
      -- map, the client's image certificate the server's, its index reader)
      L.Mem s γr nid γn.commit0 →
      -- (M6b-6) the snapshot above raft's restart commit (`rnRestartOk_winAbove`'s first conjunct, recorded at the
      -- `Ready`'s receive: `rnBusyS`, carried by `rnApSnap`): with `g < i` the live take's `x0 < i`
      γn.commit0 < uint.nat sv.Metadata'.Index' →
      -- (keepfix (c) step 1, sub-goal 2) the raft term mirror after the payload's `SetRaftTerm` not 0 (the
      -- reload stores the snapshot's pair at it)
      rtMax rtm rt ≠ W64 0 →
      -- (F9) a mode the server runs in (the convention: `EtcdServer__apply.lean:44`)
      E.authMode ≠ .any →
      -- the snapshot past the applied index, below `2^61`, at least the boot log
      -- (R2d'a task 4) Go's applied index at most the ghost one, the snapshot strictly above the ghost
      -- one (A8, derived since S1: `rnRestartOk_winAbove`)
      uint.Z ai ≤ uint.Z g → uint.Z g < uint.Z sv.Metadata'.Index' →
      uint.Z sv.Metadata'.Index' < 2 ^ 61 →
      (γr.raft.raft.boot.length : Int) ≤ uint.Z sv.Metadata'.Index' →
      -- the applied log `A` through `ai`, the consistent index at most the applied one
      uint.Z g = A.length → uint.Z (ciEff γ st.k) ≤ uint.Z g →
      -- (d6 round (B) B2, Finding 12's correction; PROPOSED, pending E) the processed-through index at most the ghost
      -- applied one (`run`'s `loopOk`), so at most the snapshot's (`applySnapshot.specSnapM`'s `hp`)
      uint.Z st.p ≤ uint.Z g →
      -- (R2d'a task 4) the image's members have the model's ids (`restReplay_memKeys`); (B6′, 2026-12-04,
      -- coordinator-E #50 7402647883) and their peer URLs (`restReplay_memPeers`), which `applySnapshot`
      -- passes to `RaftCluster.Recover.spec`
      (∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
        ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) →
      -- (#102 item 11, 2026-12-22) and the image's buckets the model's (`restReplay_bk`), for `applySnapshot`'s
      -- cluster version (`clusterVerIn`)
      r0.bk = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk →
      -- a fresh cluster's start (`snapRecv_image`'s), in either compaction mode (review R1's F7: a
      -- mode-on committed log has no compaction, `plainLogOn`, so its records are at `-1` in both)
      γr.raft = ⟨γr.raft.raft, [], W64 0⟩ → γr.kv.c0 = W64 0 →
      γr.kv.ch0 = apply.alarmChain E.authOn false false → γr.kv.log0 = [[], []] →
      -- (until the lease-expiry plan's S2–S4, 2026-11-05, also `γr.kv.lg = false`: a cluster that
      -- grants no lease, the lease-grant plan's D2 interim restriction)
      -- the batch's term good for a log at least the snapshot's (the merge's guard)
      γn.node = γr.raft.raft → uint.nat sv.Metadata'.Index' = n → γn.snap0 ≤ n →
      -- (auth-lease S4 item 7b F4) outside the cluster's no-snapshot mode (the payload's, `rnApSnap`): the
      -- snapshot path frees the lessor window
      ¬ clusterNoSnap γr.raft.raft.cl →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
          -- (keepfix (c) step 1) the apply thread's mirror of the raft term field
          ciRaftTerm γ.ci rtm ∗
          isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl)
            (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0) (TMh := TMht γr.raft.raft.cl tag0) ∗ isServerApplyAll s γr ∗
          srvMemberIDAddr s ↦□ nid ∗
          -- the payload (`rnApSnap`'s)
          taEntriesAddr ap ↦□ es ∗ es ↦*□ ([] : List Loc) ∗
          taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
          (letI := srvStor (GF := GF) γr.raft.raft; iprop(snapshotCert γr.raft.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
            nodeSnapLocal γr.raft.raft.cl nid sv.Metadata'.Index')) ∗
          -- (sweep repairs 1, W2) the first send's payload: the WAL's records at or above the
          -- snapshot's index (`rnApSnap`'s)
          taNotifycAddr ap ↦□ nc ∗
          isNotify2 γnc nc (rnSnapSent1 γn.wal γn.walK.γc sv.Metadata'.Index') iprop(True) ∗
          notifyRcvN γnc 0 ∗
          taRaftAdvancedCAddr ap ↦□ rac ∗
          rnAdvChan rac (letI := srvStor (GF := GF) ρ.raft.raft
            iprop(nodeAppliedLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
              nodeCommitLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
              srvFrozenAt γs (uint.nat sv.Metadata'.Index') ∗
              srvFrozenBelow γs (uint.nat sv.Metadata'.Index') ∗
              rnWalHanded γn (uint.nat sv.Metadata'.Index'))) ∗
          taRaftTermAddr ap ↦□ rt ∗ taReplayField ap ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
          -- the apply thread's resources, as `spec`'s
          epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
          srvSnapState s ep mst γs ai (W64 0) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
          ciApplying ci a t ∗ srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
          srvApplyKVM s E ρ.wait γ ρ.lw x sa (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
          srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ kvAppliedM γr.raft γr.kv A x sa ∗ srvRestRpM E γr A r0 ∗
          srvApRes s γr k0 A ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
          rnWalTokA γn (srvRAddr s) q L.Own L.Cb L.Hn ∗
          -- the snapshot path's resources (`srvSnapRO`'s configuration rebuild over
          -- `isServerApplyAll`'s two fields)
          -- (auth on: the store's invariant and snapshot clause are `srvSnapRO`'s row
          -- `authSnapKitM`); (restart S6, CP2 route (C)) at the ghost index `g`
          -- (M6b-6) at the mode
          srvSnapOwnL (some L) s ci E γr γ g (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0) ∗
          -- (J8a-4's, 2026-11-01) `applySnapshot.specSnapM`'s meta reads of the backend it opens, at
          -- the apply names `γ` (`bootOk`'s `#HmetaSnap`, which `run` carries; keepfix (c), S2: `srvMetaSnap`'s
          -- text, at the lock resource `metaTMR` of the server's cluster)
          □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
            ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
            backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
            backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
            ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
              backend.isBackend γB P W
                (batchLockInv (γ.withPh π) (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) π γB P Ir' Q')) b -∗
              metaSlot γB P b -∗
              applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
          -- (D1, ledger "Amendment D1 applyAll.specSnapM") `SetRaftTerm`'s raise kit at `CIPc` (`specBatch`'s; at the
          -- default `ciRaiseKit_srv`) and the reloaded pair's raft-term certificate at the mirror after it (default `True`)
          ciRaiseKit (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm ∗
          □ RtC γr.raft.raft.cl sv.Metadata'.Index' (rtMax rtm rt) }}
        (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
          (Val #ap))
      {{ RET #();
          ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
            (st' : ApplyState) (A' : List EntryModel) (cs' : Loc),
            ⌜beSucc γ E γ' E'⌝ ∗
            -- (keepfix (c) step 1) the mirror after `SetRaftTerm`
            ciRaftTerm γ'.ci (rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ isServerM s γ' ci TM' E' ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ'.ph.ls)
              (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (TMh := TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗ srvApRes s γr k0 A' ∗
            srvRLogLb γr.raft A' ∗
            epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
            epConfState ep cs' ∗ epCsAt ρ.raft γn.k0 A' cs' ∗
            srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) ∗ applyThreadOpt γ' qo st' ∗
            applyBackend γ' ci b' ∗ ⌜srvBeTie E' b'⌝ ∗ ciApplying ci a t ∗
            srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
            srvAppliedOwn γr sv.Metadata'.Index' ∗ appliedAtLeast γr sv.Metadata'.Index' ∗
            srvWTTaken γp.cnt w ∗
            (∃ x' : apply.ApplyKV, srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (be s E' ρ.lw) (Chan γ' ρ.lw) ∗
              appliedLogAt γr sv.Metadata'.Index' x'.log ∗
              kvAppliedM γr.raft γr.kv A' x' (kvAuth γr.kv A') ∗ srvRestM E' γr k0 A') ∗
            (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q L.Own L.Cb L.Hn ∗
            srvSnapOwnL (some L) s ci E' γr γ' sv.Metadata'.Index' (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
            -- (AR-9, 2026-12-02) loaded (`loopOkL`: the swap's load, `snapSt`)
            ⌜loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
              A <+: A' ∧ (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' ∧
              lastTermIs A' sv.Metadata'.Term'⌝ }}

/-- **`applyAll`'s spec** (J8b, 2026-11-01): both cases, a batch of entries (`specBatch`) and a
snapshot payload, for the link; (the auth component's stage 2, 2026-11-04) both in the server's auth
mode (`specSnapM`; until then `specSnap`, the off case, deleted with the run swap, R2d'a swap
batch 5). -/
abbrev EtcdServer.applyAll.spec : Prop :=
  EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) ∧
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) none

end spec

end EtcdGrove
end Perennial
