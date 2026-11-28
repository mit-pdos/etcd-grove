/-
The apply loop's step `applyAll` (`server.go`: a batch from raft applied, the applied index's
waiters triggered, the snapshot trigger): the shared vocabulary of the specs of `applyAll`,
`applySnapshot`, `Backend`, `snapshotIfNeededAndCompactRaftLog`, `shouldSnapshotToDisk`,
`shouldSnapshotToMemory` and the trust-boundary contracts `snapshot`, `compactRaftLog`, and the
merge's network payload `srvNet` (moved here from `InvBuild` in S1, 2026-10-31). Lean-first (no Rocq counterpart); the request
path's unit 4b (2026-10-13).

**The server, as `applyAll` sees it** (`isServerApplyAll s γr`, persistent, beside the apply
thread's `isServer`): the applied index's waiters (`applyWait`, a `WaitTime` for
`appliedAtLeast γr`, `isWaitTime`), the raft wrapper's `msgSnapC` (a bag of the raft node's
`MsgSnap`s, `rnSnapMsg`: since S1, 2026-10-31, `applyAll` merges a received one, behind the fork's
index guard; from D19p, 2026-10-18, until then it never delivered), the transport (`netTransport`
at `srvNet`, for `sendMergedSnap`), the KV's start values, the configuration's
`SnapshotCount`.

**The apply thread's own snapshot state** (`srvSnapState s ep`): `ep.diskSnapshotIndex`,
`ep.memorySnapshotIndex`, `s.forceDiskSnapshot` (the apply thread's: `ForceSnapshot` is called by
the apply package, `snapshot` resets it), and a reader slot of `s.bemu` (`Backend` read-locks it;
`applySnapshot`, the writer, does not run: raft's contract hands over no snapshot).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeBridge
public import Proof.go_etcd_io.raft.v3.InvMemstorage
public import Proof.go_etcd_io.raft.v3.MemstorageApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev srvForceSnapAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"forceDiskSnapshot" s
abbrev epDiskSnapAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"diskSnapshotIndex" ep
abbrev epMemSnapAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"memorySnapshotIndex" ep
abbrev taSnapshotAddr (ta : Loc) : Loc := structFieldRef toApply go!"snapshot" ta
abbrev taSnapshotPersistedCAddr (ta : Loc) : Loc := structFieldRef toApply go!"snapshotPersistedC" ta
abbrev taRaftStorageReadyCAddr (ta : Loc) : Loc := structFieldRef toApply go!"raftStorageReadyC" ta
abbrev taWaitForStorageAddr (ta : Loc) : Loc := structFieldRef toApply go!"waitForStorageBeforeApply" ta
abbrev taApplyCompletedCAddr (ta : Loc) : Loc := structFieldRef toApply go!"applyCompletedC" ta
abbrev taOnApplyCompletedAddr (ta : Loc) : Loc := structFieldRef toApply go!"onApplyCompleted" ta
abbrev epRaftTermAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"raftTerm" ep
abbrev epReplayTermsAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"replayTerms" ep
abbrev taRaftTermAddr (ta : Loc) : Loc := structFieldRef toApply go!"raftTerm" ta
abbrev taReplayTermsAddr (ta : Loc) : Loc := structFieldRef toApply go!"replayTerms" ta
abbrev srvInflightAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"inflightSnapshots" s

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (pr-nocrash etcd#22223, 2026-11-28) **A batch's finishing, at its fields** (`taDoneOk`), read
by `toApply.notifyApplyCompleted`. -/
def taDoneAt (ta : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ (f : GoFunc) (c : GoChan), taOnApplyCompletedAddr ta ↦□ f ∗ taApplyCompletedCAddr ta ↦□ c ∗
    taDoneOk f c R)

/-- (pr-nocrash etcd#22223) **An entries batch's channels at its fields** (`taChansN`). -/
def taChansAtN (ta : Loc) (R : IProp GF) : IProp GF :=
  iprop(taWaitForStorageAddr ta ↦□ false ∗
    (∃ (c : GoChan) (γc : ChanNames), taRaftStorageReadyCAddr ta ↦□ c ∗
      ownBroadcastChan c γc iprop(True) .Unknown) ∗
    taDoneAt ta R)

/-- (pr-nocrash etcd#22223) **A snapshot batch's channels at its fields** (`taChansS`). -/
def taChansAtS (ta : Loc) (S1 : IProp GF) : IProp GF :=
  iprop((∃ (c : GoChan) (γc : ChanNames), taSnapshotPersistedCAddr ta ↦□ c ∗
      ownBroadcastChan c γc S1 .Unknown) ∗
    taChansAtN ta iprop(True))

/-- (pr-nocrash etcd#22223, 2026-11-28) `ep`'s merge fields (`raftTerm`, `replayTerms`), at any values. -/
def epMergeOwn (ep : Loc) : IProp GF :=
  iprop(∃ (rt : w64) (terms : GoSlice), epRaftTermAddr ep ↦ rt ∗ epReplayTermsAddr ep ↦ terms)

/-- (pr-nocrash etcd#22223) **`ep`'s merge fields after a batch** of raft term `rt` at the log length `n`:
what `run`'s merged-snapshot job reads (until the PR `applyAll` merged a queued `MsgSnap` itself,
at its batch's `rt` and replay view). -/
def epMergeAt (ep : Loc) (γ : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(∃ terms : GoSlice, epRaftTermAddr ep ↦ rt ∗ epReplayTermsAddr ep ↦ terms ∗
    rnRtOk γ rt n ∗ rnReplayJob γ terms rt n)

theorem epMergeAt_own (ep : Loc) (γ : RNNames GF) (rt : w64) (n : Nat) :
    epMergeAt (GF := GF) ep γ rt n ⊢ epMergeOwn ep := by
  unfold epMergeAt epMergeOwn
  iintro ⟨%terms, Hrt, Htm, -, -⟩
  iexists rt, terms
  iframe Hrt Htm

/-- (pr-nocrash etcd#22223) **A batch's channels at its fields**, from the payload's (`taChansN`) and the
fields of the struct `ta` holds read-only. -/
theorem taChansAt_of (ta : Loc) (v : toApply) (R : IProp GF) :
    taWaitForStorageAddr ta ↦□ v.waitForStorageBeforeApply' -∗
    taRaftStorageReadyCAddr ta ↦□ v.raftStorageReadyC' -∗
    taOnApplyCompletedAddr ta ↦□ v.onApplyCompleted' -∗ taApplyCompletedCAddr ta ↦□ v.applyCompletedC' -∗
    taChansN v R -∗ taChansAtN ta R := by
  iintro #Hw #Hr #Ho #Ha Hc
  iunfold taChansN at Hc
  icases Hc with ⟨%Hwf, ⟨%γc, #Hb⟩, Hd⟩
  iunfold taChansAtN
  isplitr
  · rw [← Hwf]; iexact Hw
  isplitr
  · iexists v.raftStorageReadyC', γc; iframe Hr Hb
  iunfold taDoneAt
  iexists v.onApplyCompleted', v.applyCompletedC'
  iframe Ho Ha Hd

/-- (pr-nocrash etcd#22223) **At the term `0` a replay view tells nothing** (any slice): a sent `MsgSnap`
has a term (`sentMsg_shape`), so none is at `0`. -/
theorem rnReplayJob_zero (γ : RNNames GF) (terms : GoSlice) (n : Nat) :
    ⊢ rnReplayJob (GF := GF) γ terms (W64 0) n := by
  letI := srvStor (GF := GF) γ.node
  iunfold rnReplayJob
  imodintro
  iintro %sm %ci %hc #Hs
  obtain ⟨ht, hz, -, -⟩ := hc
  ihave %shape := sentMsg_shape γ.node.cl srvClusterN γ.id sm $$ Hs
  exact False.elim (shape.1.2.2.2.1 (by rw [ht]; exact msgSnap_not_termless) hz)

/-- (pr-nocrash etcd#22223) **`ep`'s merge fields at `run`'s start** (`raftTerm` `0`, `replayTerms` nil). -/
theorem epMergeAt_zero (ep : Loc) (γ : RNNames GF) (terms : GoSlice) (n : Nat) :
    epRaftTermAddr ep ↦ W64 0 ∗ epReplayTermsAddr ep ↦ terms ⊢ epMergeAt (GF := GF) ep γ (W64 0) n := by
  iintro ⟨Hrt, Htm⟩
  iunfold epMergeAt
  iexists terms
  iframe Hrt Htm
  isplitr
  · iunfold rnRtOk; ileft; ipureintro; rfl
  iapply rnReplayJob_zero

/-- (pr-nocrash etcd#22223) **A replay view above the restart point tells nothing** (any slice). -/
theorem rnReplayJob_above (γ : RNNames GF) (terms : GoSlice) (rt : w64) (n : Nat)
    (h : γ.a0 = [] ∨ γ.a0.length < n) : ⊢ rnReplayJob (GF := GF) γ terms rt n := by
  iunfold rnReplayJob
  imodintro
  iintro %sm %ci %hc -
  exfalso
  obtain ⟨-, -, hlt, -⟩ := hc
  rcases h with h | h
  · rw [h] at hlt; simp at hlt
  · omega

/-- The replay view of the particular Ready copied into this apply job. -/
def taReplayField (ta : Loc) : IProp GF :=
  iprop(∃ terms : GoSlice, taReplayTermsAddr ta ↦□ terms)

instance taReplayField_persistent (ta : Loc) : Persistent (taReplayField (GF := GF) ta) := by
  unfold taReplayField; infer_instance

/-- The queued batch's header and the term-history evidence for its contents. -/
def taReplayBatch (ta : Loc) (γ : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(∃ terms : GoSlice, taReplayTermsAddr ta ↦□ terms ∗ rnReplayJob γ terms rt n)

instance taReplayBatch_persistent (ta : Loc) (γ : RNNames GF) (rt : w64) (n : Nat) :
    Persistent (taReplayBatch ta γ rt n) := by unfold taReplayBatch; infer_instance

/-- `s.bemu`'s lock invariant at fraction `q`: `s.be` at half the fraction, holding the real
backend `d`, the current backend's ghost variable `γbe` at `d` at half the fraction, and
`d`'s persistent facts (`srvBeRO`). (D22 receiver epochs, S7b, 2026-10-23: the other half of `s.be`
and a quarter of `γbe` are the apply thread's, `srvBeOwn`, a quarter of `γbe` the write budget's,
`srvWTPool`; `applySnapshot` holds all of them to swap the backend. Until then (D19i part 2) the
other half of `s.be` was `↦□`, `NewServer`'s, so the backend was known for good, which
`applySnapshot`'s store refutes.) (Strict M1, 2026-11-06: the backend a `mvcc.KBReal`, the ghost
variable at its key `bkKey d`, as `srvBeOwn`.) -/
def bemuP (s : Loc) (γbe : GName) (q : Qp) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, srvBeAddr s ↦{DFrac.own q.half} srvBeIface d.be ∗
    dghostVar γbe (DFrac.own q.half) (bkKey d) ∗ srvBeRO d)

/-- **What the server's messages carry over the network** (D21 M2, 2026-10-19; the network's
payload, `NetPayload`; 2026-10-27: the node API's): persistently, the protocol facts
(`sentMsg`); once, the credits of a `MsgReadIndex` or a forwarded `MsgProp`, delivered at most
once; any other message may be duplicated, its credits made anew (`msgCredits_intro`, any but a
`MsgProp`'s; 2026-10-30, the repair: until then `msgCredits_none`). (2026-10-19,
D22 S-i) A snapshot's database image carries `srvImage` (`dbImage` at the fresh cluster's start;
the server's clusters send no snapshot); (2026-11-03, the auth-on pair's F8) in the cluster's auth
mode, `srvImageM γ.authOn` (`srvImageOn` when it runs auth on). (2026-10-31, S1: moved here from `InvBuild`, for
`isServerApplyAll`'s transport.) (raft-entsize §4, 2026-11-10) Its messages are of bounded size when the
cluster states a bound on proposed data (`Sz`). -/
def srvNet (γ : SrvRaft) : NetPayload GF :=
  letI := srvStor (GF := GF) γ
  { P := fun st => iprop(∃ sid, sentMsg γ.cl srvClusterN sid st)
    O := fun st => msgCredits γ.cl srvClusterN st
    once := fun st => st.msg.Type' = MsgReadIndex ∨ st.msg.Type' = MsgProp
    P_pers := fun st => by infer_instance
    dup := fun st h => msgCredits_intro γ.cl srvClusterN st (fun e => h (Or.inr e))
    Sz := γ.cl.maxData ≠ none
    img := fun i D => srvImageM γ.authOn γ i D
    img_pers := fun i D => by infer_instance }

/-- The namespace of `s.inflightSnapshots`'s invariant. -/
def srvInflightN : Namespace := nroot .@ "etcdserver_inflight_snapshots"

/-- **`s.inflightSnapshots`** (persistent; D22 S-h, 2026-10-20): the atomic count of merged
snapshots in flight, in an invariant with no content (`sendMergedSnap` adds `1`, its release
goroutine `-1`, `compactRaftLog` skips the compaction while it is not `0`: liveness only, the
proofs read nothing of its value). -/
def srvInflight (s : Loc) : IProp GF :=
  inv srvInflightN iprop(∃ n : w64, sync.atomic.ownInt64 (srvInflightAddr s) (DFrac.own 1) n)

instance srvInflight_persistent (s : Loc) : Persistent (srvInflight (GF := GF) s) := by
  unfold srvInflight; infer_instance

/-- **A reader slot of `s.bemu`** at its lock invariant over the current backend's ghost variable
`γbe` (D22 receiver epochs, S7b: the apply thread's, for `Backend` and, for `applySnapshot`, the
lock's write side; the storage-version monitor's, `srvSVRes`). -/
def srvBemuReaderAt (s : Loc) (γbe : GName) : IProp GF :=
  sync.ownRWMutex (srvBemuAddr s) (bemuP s γbe)

/-- **A reader slot of `s.bemu`** (for `Backend`: the quota checks' and `v3rpc.Server`'s), at
some current backend's ghost variable. -/
def srvBemuReader (s : Loc) : IProp GF :=
  iprop(∃ γbe : GName, srvBemuReaderAt s γbe)

/-- The outgoing snapshot channel and storage certificate of the node whose
Ready batch the apply worker received. -/
def srvMergeAttachment (s : Loc) (rd : ReadNames) (γ : RNNames GF) : IProp GF :=
  letI := srvStor (GF := GF) γ.node
  iprop(∃ chan pin, rnMsgSnapCAddr (srvRAddr s) ↦□ chan ∗ isRNMsgSnapC γ chan ∗
    dghostVar pin DFrac.discard γ.nl.installs ∗ nodeTagPin γ.node.cl γ.nl
      (fun sv => iprop(snapshotValid γ.node.cl sv ∗ srvStoredOrigin γ.node.cl rd.cursor pin γ.snap0 sv)))

instance (s : Loc) (rd : ReadNames) (γ : RNNames GF) :
    Persistent (srvMergeAttachment (GF := GF) s rd γ) := by
  unfold srvMergeAttachment; infer_instance

/-- **The server, as `applyAll` sees it** (persistent; see the file header). -/
def isServerApplyAll (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop(∃ (wt : GoInterface) (msc : Loc) (sc : w64),
    srvApplyWaitAddr s ↦□ wt ∗ isWaitTime wt (appliedAtLeast γr) ∗
    rnMsgSnapCAddr (srvRAddr s) ↦□ msc ∗
    -- (2026-10-30, the repair: snapshots allowed) a bag of raft's `MsgSnap`s (`rnSnapMsg`, the
    -- raft loop's `processMessages`); until then it never delivered (D19p: `□ (∀ m, P m -∗ False)`);
    -- (2026-10-31, S1) the raft node's, of the server's raft names (until then any `P`);
    -- (R2d'a A7, 2026-11-06, DRAFT; `r2d-freeze1`'s F2) its node's id the server's member id
    -- (this member's sends); (restart3 A1, 2026-11-15, D-A0-2) the wrapper's node
    -- and its inbound methods (`rnStepIfc`, `srvProcOk`'s), which `ReportSnapshot` of a deferred or
    -- dropped merged snapshot reads
    (∃ γm : RNNames GF, ⌜γm.node = γr.raft.raft⌝ ∗ srvMemberIDAddr s ↦□ γm.id ∗ isRNMsgSnapC γm msc ∗
      rnNodeAddr (srvRAddr s) ↦□ rnNodeIface γm ∗ rnStepIfc γm (rnNodeIface γm)) ∗
    srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc ∗
    -- (D19i part 1) `s.stopping`, which `applyAll` selects on beside `raftAdvancedC`
    (∃ stg : Loc, srvStoppingAddr s ↦□ stg ∗ stopChan stg) ∗
    -- (2026-10-19, D21 M3) `SnapshotCatchUpEntries`, which `compactRaftLog` reads (2026-10-30, the
    -- repair: no bound; until then past the receipts' bound, `NewServer.spec`'s run bound, so
    -- that every compaction was at index `1`)
    -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode at least the
    -- receipts' bound (which bounds the applied index: compactions at index `1` only)
    (∃ scu : w64, srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z scu⌝) ∗
    -- (D22 S-h, 2026-10-20) `s.inflightSnapshots`, which `compactRaftLog` reads and
    -- `sendMergedSnap` writes
    srvInflight s ∗
    -- (2026-10-26) the logger, which `compactRaftLog` logs with
    (∃ l : Loc, srvLgAddr s ↦□ l ∗ zapLoggerOk l) ∗
    -- (2026-10-31, S1) the raft wrapper's started transport, of the server's network
    -- (`srvNet`), which `sendMergedSnap` sends the merged snapshot through
    (∃ (tr : GoInterface) (γn : NetNames GF) (lid : w64) (S TS : IProp GF),
      rnTransportAddr (srvRAddr s) ↦□ tr ∗ netTransport γn lid tr S TS ∗
      ⌜γn.N = srvNet γr.raft.raft⌝) ∗
    -- (2026-10-31, S1) the KV's start values (`NewServer.spec`'s), which the merged snapshot's
    -- image (`srvImage`'s) is of
    ⌜γr.kv.c0 = W64 0 ∧ γr.kv.log0 = [[], []]⌝)

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
instance isServerApplyAll_persistent (s : Loc) (γr : ReadNames) :
    Persistent (isServerApplyAll (GF := GF) s γr) := by
  unfold isServerApplyAll; infer_instance

/-- (2026-10-30, the repair) **What `CreateSnapshot` at the applied index `ai` of term
`at'` takes of the cluster and the storage** (persistent): the storage's invariant at the node
of key `nk` (the node's storage key)'s justifications, the node's delivered log past `ai` (`J.DL`), raft's committed log at the
server (its registry, `srvClusterOk`) and a committed log `A` of length `ai` whose last term is
`at'` (`snapshotCert_make`'s). -/
def srvSnapStor (ms : Loc) (γs : MemStorNames) (γr : ReadNames) (nk : GName) (ai at' : w64) :
    IProp GF :=
  letI : MemStorReg GF := ⟨γr.raft.raft.reg⟩
  iprop(srvCreateMem ms γs γr.raft.raft.cl nk γr.cursor ∗ monoNatLbOwn γr.cursor (uint.nat ai) ∗ nodeCommitLb γr.raft.raft.cl nk (uint.nat ai) ∗
    srvRaftLogInv γr.raft ∗
    ∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜uint.Z ai = A.length ∧ lastTermIs A at'⌝)

/-- **The apply thread's snapshot state** (see the file header) at the applied index `ai`: the
snapshot indices at most `ai`, the raft wrapper's `MemoryStorage` `ms`, and (2026-10-30, the
repair: raft's two-writer `MemoryStorage` specs, R1) the storage's stored snapshot index at least
`sl` (`memSnapLb`, persistent: `CreateSnapshot` gives it at `ai`, which `compactRaftLog` then
compacts below). Until the repair: the application's shared snapshot token (`memSnapRO`,
`memKey`, the counter `γss` in `srvStorTokN`'s invariant, D22 J4).

(2026-10-30, the repair: snapshots allowed) The in-memory snapshot (every `memorySnapshotCount =
100` entries) and the disk one reach `CreateSnapshot`, its `snapshotValid` from the cluster's
registry (`srvSnapStor`, `srvClusterOk`); the frozen entry at the applied index is
`srvSnapFrozen`'s (P8: its own predicate). -/
def srvSnapState (s ep ms : Loc) (γs : MemStorNames) (ai sl : w64) : IProp GF :=
  iprop(∃ (d m : w64) (f : Bool), epDiskSnapAddr ep ↦ d ∗ epMemSnapAddr ep ↦ m ∗
    srvForceSnapAddr s ↦ f ∗ ⌜uint.Z d ≤ uint.Z ai ∧ uint.Z m ≤ uint.Z ai⌝ ∗
    rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗ memSnapLb γs (uint.nat sl))

/-- (2026-10-30, stage P's P8) **The storage's entries frozen through the applied index `ai`**
(persistent): the entry at `ai` frozen (`CreateSnapshot`'s), every entry below it frozen or
compacted (`Compact`'s). Taken by the snapshot-only statements (`snapshot.spec`,
`snapshotIfNeededAndCompactRaftLog.spec`); until P8 a part of `srvSnapState`. -/
def srvSnapFrozen (γs : MemStorNames) (ai : Nat) : IProp GF :=
  iprop(srvFrozenAt γs ai ∗ srvFrozenBelow γs ai)

instance srvSnapFrozen_persistent (γs : MemStorNames) (ai : Nat) :
    Persistent (srvSnapFrozen (GF := GF) γs ai) := by
  unfold srvSnapFrozen srvFrozenAt srvFrozenBelow; infer_instance

/-- (2026-10-31, the snapshot track) **`ep.confState` reports the voters** (persistent): a
read-only conf state of the cluster's simple membership (D3: the membership at every index,
`srv_confAt_simple`), what `CreateSnapshot` takes non-`nil` and `snapshotCert_make` at the
membership. In Go `ep.confState` is raft's answer to the last validated conf change
(`server.go:2052`), or the stored snapshot's (`:808`) or an applied one's (`:1174`).
`notes/snapshot-sorries-plan.md`, #9. -/
def epCsCfg (γr : ReadNames) (cs : Loc) : IProp GF := epCsVoters γr.raft cs

instance epCsCfg_persistent (γr : ReadNames) (cs : Loc) : Persistent (epCsCfg (GF := GF) γr cs) := by
  unfold epCsCfg; infer_instance

/-- (2026-10-31, the snapshot track) **The storage's entry at the applied index `ai`, frozen, of
the applied term `at'`** (persistent): `CreateSnapshot` names the snapshot's term the storage
entry's (`storage.go:257`), which `snapshotCert_make` needs to be the committed log's last
(`srvSnapStor`'s `A`); or nothing applied (`ai = 0`, where no snapshot is taken).
`notes/snapshot-sorries-plan.md`, #9. -/
def srvFrozenTerm (γs : MemStorNames) (ai at' : w64) : IProp GF :=
  iprop(⌜uint.nat ai = 0⌝ ∨ ∃ e : EntryM, memLog γs (uint.nat ai) DFrac.discard [e] ∗ ⌜e.Term' = at'⌝)

instance srvFrozenTerm_persistent (γs : MemStorNames) (ai at' : w64) :
    Persistent (srvFrozenTerm (GF := GF) γs ai at') := by
  unfold srvFrozenTerm; infer_instance

/-- A lower bound of the stored snapshot index is one of every smaller index. -/
theorem srvSnapState_sl_le (s ep ms : Loc) (γs : MemStorNames) (ai sl sl' : w64)
    (h : uint.Z sl' ≤ uint.Z sl) :
    srvSnapState (GF := GF) s ep ms γs ai sl ⊢ srvSnapState s ep ms γs ai sl' := by
  iintro H
  iunfold srvSnapState at H
  icases H with ⟨%d, %m, %f, Hd, Hm, Hf, %Hdm, #Hms, #Hlb⟩
  iunfold srvSnapState
  iexists d, m, f
  iframe Hd Hm Hf Hms
  isplitr
  · ipureintro; exact Hdm
  iapply memSnapLb_mono γs (uint.nat sl) (uint.nat sl') (by word) $$ Hlb

/-! ## The apply thread's backend, per batch (D22 receiver epochs, S7f) -/

/-- **The apply environment `E` on another backend** (D22 receiver epochs, S7f, 2026-10-23): the
backend tie `BT` (the server's `srvBkTie B'`), the batch lock's invariant `Pk` and hook `f`, the
consistent index's resources `ciC`, the rest buckets' resource `RO` and the write right `RW` of that
backend; every other field (the store's handle `kv` and names `γ`, `γs`, the witness `Nx`, the
permit `Cp`, `RD`, `γrev`, `authMode`, `FS`, `γbe`) kept. What `applySnapshot`'s `NewUberApplier`
takes after the swap. (Strict M1, 2026-11-06: the store is restored in place, `KV.Restore`, so its
names `E.γ` are kept, the backend named by the tie; until then the store's names at the physical
names `p`, `mvcc.StoreNames.withPhys`.) -/
def apply.AEnv.onBe (E : apply.AEnv GF) (BT : mvcc.KBReal → IProp GF) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (ciC : IProp GF → w64 → Prop) (RO : apply.RestM → IProp GF) (RW : IProp GF) :
    apply.AEnv GF :=
  { E with BkTie := BT, Pk := Pk, f := f, ciC := ciC, RO := RO, RW := RW }

/-- **The apply thread's backend after a batch** (D22 receiver epochs, S7f): the protocol's names
`γ'` are `γ`'s at some physical names, the environment `E'` is `E` on some backend
(`AEnv.onBe`). `applyAll` keeps its backend but `applySnapshot` moves it (S8). -/
def beSucc (γ : ApplyNames) (E : apply.AEnv GF) (γ' : ApplyNames) (E' : apply.AEnv GF) : Prop :=
  γ' = γ.withPh γ'.ph ∧ ∃ (BT Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (ciC : IProp GF → w64 → Prop)
    (RO : apply.RestM → IProp GF) (RW : IProp GF), E' = E.onBe BT Pk f ciC RO RW

theorem beSucc_refl (γ : ApplyNames) (E : apply.AEnv GF) : beSucc γ E γ E :=
  ⟨rfl, E.BkTie, E.Pk, E.f, E.ciC, E.RO, E.RW, rfl⟩

theorem beSucc_trans {γ γ' γ'' : ApplyNames} {E E' E'' : apply.AEnv GF}
    (h1 : beSucc γ E γ' E') (h2 : beSucc γ' E' γ'' E'') : beSucc γ E γ'' E'' := by
  obtain ⟨hg1, b1, P1, f1, c1, RO1, RW1, rfl⟩ := h1
  obtain ⟨hg2, b2, P2, f2, c2, RO2, RW2, rfl⟩ := h2
  refine ⟨?_, b2, P2, f2, c2, RO2, RW2, rfl⟩
  obtain ⟨⟩ := γ; obtain ⟨⟩ := γ'; obtain ⟨⟩ := γ''
  simp only [ApplyNames.withPh, ApplyNames.mk.injEq] at hg1 hg2 ⊢
  grind

/-- The environment's logical fields, kept by `beSucc`. -/
theorem beSucc_γbe {γ γ' : ApplyNames} {E E' : apply.AEnv GF} (h : beSucc γ E γ' E') :
    E'.γbe = E.γbe := by
  obtain ⟨-, b, P, f, c, RO, RW, rfl⟩ := h; rfl

/-- The batch's claims do not depend on the environment's backend. -/
theorem batchWaitOk_beSucc {γ γ' : ApplyNames} {E E' : apply.AEnv GF} (h : beSucc γ E γ' E')
    (ρ : ReqNames) (ms : List EntryModel) : batchWaitOk ρ E' ms = batchWaitOk ρ E ms := by
  obtain ⟨-, b, P, f, c, RO, RW, rfl⟩ := h; rfl

/-- The write budget does not depend on the environment's backend (only on `γbe`). -/
theorem srvWTPool_beSucc {γ γ' : ApplyNames} {E E' : apply.AEnv GF} (h : beSucc γ E γ' E')
    (γp : WTNames) : srvWTPool E' γp = srvWTPool E γp := by
  obtain ⟨-, b, P, f, c, RO, RW, rfl⟩ := h; rfl

end defs

end EtcdGrove
end Perennial
