/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3/M4; branch `robust-scaffold/2026-12-09`, not for landing).** `I_comp`'s laws
(`CompRealize.lean`'s realization), after `RestartComp.lean`: (2) boot's and (4) newServer's `.image w` arms are its
`I_comp_boot_image_X`/`I_comp_newServer_image_X` at `compRP` (P-C1: the keep's and code's WAL store over `walRepR`), so
`I_comp_laws` takes `RestartComp.lean`'s four named restart laws; (4)'s `.fresh` arm is `RestartComp.lean`'s
`newServerF.law`; (2)'s `.fresh` arm is proved (#92 item 4; `DataBootF.lean`'s open case `dataBootF_snapLeft` under it),
(3) is proved (hKBnone (C′), 2026-12-10, retired the parked `hKBnone` and `compCrash_unbornF`'s `hUnsCarry`: the
member invariant's tie carries the client's lineage witness, `phaseTie`; M′ retired `hgap`; #92 tornwin proved
`hTornWin`, `compTornWinRow_crash`; F12 T6 removed `hUnsNamed` and `hB2`, now the member invariant's unsaved WAL's tie
and the named law `compCrashPreRaft.law`), and (5) is proved (owners in `SCAFFOLD.md`, "I_comp").

Defs tier: definitions and laws (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberWalBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompFirst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRestCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTakeRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashCreated
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataBootF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR MemberDur DiskImage WalAbs DataAbs DataN DataG dataIdle dataCarry dataFresh
  dataBorn dataBornCertsAt)

/-! ## `dataImgRec.law`'s witness at dist's image certificate (D13 (3), n2os, 2026-12-09) -/

section imgRec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`dataImgRec.law` at dist's image certificate** (its non-vacuity witness; the M5 discharge's shape): a client whose
certificate is `srvImageM γ` and whose index is the stored consistent index `metaIdxOf` meets the law: the certificate
stores `j` under the `meta` bucket's consistent-index key (`srvImageM_meta`'s `metaIs`), so the bucket is there and
`metaIdxOf_encMeta` reads `j`. -/
theorem dataImgRec_srvImageM (L : GooseLocalGS GF) (cl : Perennial.EtcdGrove.Robust.DataCl GF) (γ : SrvRaft)
    (hI : ∀ j D, cl.imgC j D = (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; srvImageM γ j D))
    (hx : ∀ D, cl.idx D = uint.nat (bkImage.metaIdxOf D)) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; Perennial.EtcdGrove.Robust.dataImgRec.law cl) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  intro j Dj hj0
  rw [hI j Dj]
  iintro H
  ihave ⟨%hm, -⟩ := srvImageM_meta γ j Dj $$ H
  ipureintro
  have h1 := hm.1.1
  refine ⟨?_, by rw [hx Dj, bkImage.metaIdxOf_encMeta h1]⟩
  unfold encMeta at h1
  simp only [hj0, ↓reduceIte] at h1
  unfold Perennial.EtcdGrove.Robust.dbLive
  unfold backend.dget at h1
  rcases hD : Dj.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName with _ | m
  · rw [hD] at h1; simp at h1
  · have : (Dj !! go!"meta") = some m := hD
    rw [this]; rfl

end imgRec

/-! ## `I_comp`'s laws (the `sorry`s' owners in `SCAFFOLD.md`, "I_comp") -/

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The data rows ride the data store's client payload** (decision (d), coordinator-approved 2026-12-09): the
payload on a backend's data gives, persistently, the image's data rows `compRestD` at that data, at some registry. A
named law on the parameter `P`: discharging it is the running server's obligation (it keeps `KBc`'s image facts true
at each backend commit; today `srvKBF` in `srvKeepInv`), owned by whoever instantiates `CompP.cl` (M5). `I_comp_crash`
uses it at `KBc D D`, which `dataCarry` keeps across the crash (D1). -/
abbrev compKBRows.law (C : MemberCl) (id : w64) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γ : GName) (Dl Dc : backend.Data),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    P.cl.KBc γ Dl Dc ⊢ □ (∃ γm : GName, compRestD C id γm Dc)

/-- (S0 lazy tie, findings 1 and 8, coordinator-E #84 7581368028) **Arm (ii)'s WAL side at raft's state `S`**: the WAL
opened at the store's handle `h` (`walHdlS`, the keep `srvWalKeep h`) with its history `Hs`, synced to `m0`, and the
tie at every prefix a crash may keep (`m0 ≤ j ≤ |Hs|`: the records read there hold `S`, as the WAL's crash image, or,
the `bootFixOf` disjunct (`BootFixTie.lean`; coordinator-E #84 7587415329, approved 7587429808), the state raft's boot
law moves `S` to: catch-up's prefix P2, its `SaveSnapshot` and `Save` before its `Sync`, read ahead of `S`,
`storage/WalCatchupPrefix.lean`'s `walRead_snoc_snap_save`; P1, the snapshot record alone, reads the old state,
`walRead_snoc_snap_above`); or not opened, the tie at the boot's read history `n.o.Hs` (nothing written while closed)
with the slot's quarter of the unchosen handle (R3), unchanged (catch-up runs only with the WAL open). The tie is per
prefix of the current history, so catch-up's writes (`catchUpWithBackend`, `bootstrap.go:759-819`) are covered: before
their `Sync` by the `bootFixOf` disjunct (at a crash `raftBootFixC.law`, `bootFixOf_crash`), after it once raft's
state has moved (the raft boot law, law 3, `raftBootFix.law`). **Why the vote reset is sound**
(when catch-up raises the term it clears the vote): any message of term `T` the member sent followed a synced
`HardState` of term at least `T` (a candidate's `MsgVote` goes out after `Save`, `raft.go:314`; a term or vote change
is `MustSync`; a leader of `T` was a candidate of `T`), and a crash keeps the synced prefix, so the WAL's term bounds
every term the member externalized: raising past it with no vote drops no vote that was sent (raft's
`VoteHistOkD` records only entered votes, all at most `S.term`). -/
def compArmII [HeapGS .hasLC etcdDistGF] (C : MemberCl) (id : w64) (n : CompRN etcdDistGF) (S : RaftState) :
    IProp etcdDistGF :=
  iprop((∃ h : WalH etcdDistGF, ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ srvWalKeep h ∗
      ∃ (Hs : WalHist) (m0 : Nat), walHistH h Hs true ∗
        (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m0) ∗
        ⌜Perennial.EtcdGrove.Robust.walOkFrom m0 Hs⌝ ∗
        (∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ Hs.length⌝ -∗
          ∃ σ0 : StorContents, ⌜walRead (Hs.take j) = some σ0⌝ ∗
            (wal.crashImageR C.γ.cl S σ0 ∨ bootFixOf C.γ.cl S σ0))) ∨
    (⌜∀ σ0 : StorContents, walRead n.o.Hs = some σ0 → StorageHoldsHF S σ0⌝ ∗
      -- (F12 T6 (c), #84 7579284874) the WAL's crash image at the boot's history (the slot writes it at a restart from
      -- `compRestI`), for `compCrashPreRaft.law`
      (∃ σ0 : StorContents, ⌜walRead n.o.Hs = some σ0⌝ ∗ wal.crashImageR C.γ.cl S σ0) ∗
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw))

/-- (T6 premise, coordinator-E #84 7583160309, text OK'd 7583283154) **The data rows before `newRaftNode`**: while raft has no node (the run's
slot at arm (ii): raft's state `S` outside raft's invariant, the WAL's side `compArmII`, exclusive with arm (i) by the
handle's quarter or its history), the committed data `Dc` of the data client's payload are an image's: its rows
`compRestD` at some registry. Go (etcd fork `94728676f`): in that window (`bootstrap.go:52-158`, up to `newRaftNode`,
`server.go:321`) the backend commits only `CreateMetaBucket` (`bootstrap.go:319`, idempotent at a born member), a defrag
(`:321`, the same data), a received snapshot's db swapped in by `RecoverSnapshotBackend` (`:534`, its certificate's rows at
its index) and the commit hook's consistent index with the raft term `SetRaftTerm` set (`:724`); no apply runs, so
finding 10's retired backend (`applySnapshot`'s old backend closing after `SetBackend`, `server.go:1092`) does not arise.
Not `compKBRows.law` (tracked false, finding 10). Owner M5 (the boot's keep), beside `compKBRows.law`. -/
abbrev compKBRowsPre.law (C : MemberCl) (id : w64) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (S : RaftState) (γ : GName) (Dl Dc : backend.Data),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    compArmII C id n S ∗ P.cl.KBc γ Dl Dc ⊢ compArmII C id n S ∗ □ (∃ γm : GName, compRestD C id γm Dc)

/-- (#92 item 4, gap 3 (3a), proving-2's ruling 7575762587; ledger 2026-12-10) **The member's data client's pre-`wal.Create`
class is `CreateMetaBucket`'s**: what `memBootFK.law`'s tie premise (`bkPreImage`) needs of the boot's `P.cl.C.preCreate`
(the `.none` phase's `phaseOk`, `freshTie`). Go (etcd `94728676f`, `server/etcdserver/bootstrap.go`): before `wal.Create`
(:233 → :871) the backend commits only `schema.CreateMetaBucket` (:319) and a defrag of it (:321). Owner M5 (`compPK`):
`fun _ h => h` at the member's client, `C := ⟨bkPreImage⟩` (`DataClWitness`'s `KBpre`). -/
abbrev compPreCreate.law (P : CompP etcdDistGF) : Prop :=
  ∀ D, P.cl.C.preCreate D → Perennial.EtcdGrove.bkImage.bkPreImage D

/-- **The run's keep slot across a crash** (I_comp_crash (g), lead-approved 2026-12-09): the slot `P.srvK` at the
stores' slot name `n.γs`, its token and the generation's `crashed` give what the crash law needs of the run:
- raft's durability with the WAL area's keep (`srvDurKeep`, `srvWalKeep`: `newRaftNode` ran; the born case goes through
  `rnDurK_crash.law`), at the handle the store's one-shot `n.γhw` names (gap 1, coordinator-approved 2026-12-09:
  `⌜h.toWalA = n.a⌝ ∗ walHdlS n.γhw h`, arm (ii)'s shape; it ties the store's open arm to `srvWalKeep h` and refutes its
  closed arm). `walHdlS` is persistent, so it moves without double ownership: the custody (`compK.run` holds it today)
  hands it to this durable arm when it writes the slot at `newRaftNode` (moved, not duplicated; proving-2's write right
  `SW'` surrenders it there);
- raft's state before `newRaftNode` with its arm's crash token (an image's boot, the state not yet moved into raft's
  invariant: `nodeCrash`), and (G1, lead-approved 2026-12-09, as `srvKeepAt`'s `.first false`) the WAL as far as
  `NewServer` got: opened at the handle the store's one-shot `n.γhw` names, with the area's keep (`wal.Open`/`wal.Create`
  run before `newRaftNode`, so the store may be in `walRepR`'s open arm, whose crash needs `walCrashWal`; (B3 /
  P-C5, 2026-12-09) with the history `walHistH h Hs true` the store lent to the code, and the one pure tie the crash
  needs: a synced mark `m0` from which every prefix of `Hs` reads (`walOkFrom m0 Hs`); a crash keeps a prefix of at
  least the synced mark (`walRepR_born_crash`, fed `m0`), and the store's born arm rebuilds from that prefix's read
  facts, which, outside raft's invariant, only this tie supplies. Two producers: the restart lens
  `bootRestartG.lens_storeR`'s post `walRestartPostH` (WalRestartLens.lean:74, proving-2's MR5: `Hs := walRestartHist
  o.Hs`, `m0 := |o.Hs|`, its `walSyncedLb` and `walOkFrom_restartHist`), and the fresh path's `wal.Create` (its own
  history, `m0 := |Hs|`); at `newRaftNode` the custody's transition
  (ii) → (i) moves it into raft's `rnDurInvK`, never into both (proving-2's write right `SW'` surrenders it there),
  so arm (i) holds it inside `srvDurKeep`), or not opened
  (a half of the one-shot unshot, which refutes the store's open arm, `walHdl_PS`);
- the arm's crash token (a member not born whose raft never started: raft's initial state is in the member
  invariant's not-born arm, `compX.unborn`), with (gap (a), coordinator-approved 2026-12-09) the store's half of the
  handle's one-shot unshot, `walHdlP n.γhw`: the WAL not opened (opening it before `newRaftNode` is arm (ii), G1), so
  `walHdl_PS` refutes the store's open arm at arm (iii).
(B4, coordinator 2026-12-09) **Arm (ii)'s raft state is the closed WAL's**: `StorageHoldsHF S σ0` at the records
`σ0 = walRead n.o.Hs` of the restart phase's history (the closed arm `walClosedK`'s `Hs`, pinned at `n.o` by the
pins `γk`; no new `CompRN` field; the drop record keeps the read, `walReadsOf_restartHist`). The disk does not
determine `S` (`DiskImage`, `Abs.lean`), so the tie is the relation arm (i)'s crash gives (`memberDurOut`'s
`StorageHoldsHF S σ`). It holds because nothing writes raft's durable state between the boot's read and
`newRaftNode` (Go at the etcd pin `94728676f8`): `bootstrapRaftFromWAL` (`bootstrap.go:623-631`) only reads; Repair and
the drop record (`openWALFromSnapshot`, 824-863) keep the read; the two writers are excluded by the discharge's named
premises:
  (a) `cfg.ForceNewCluster' = false`: the force path (`bootstrap.go:688-707`) appends conf-change entries
      (`AppendAndCommitEntries`, 934-944) before `newRaftNode`; our deployments never set it
      (`examples/etcd/dist/server/server.go:133-159`: Go's zero value), and `(memberCfgD d i).ForceNewCluster' = false`
      by `rfl`;
  (b) the backend not ahead of the WAL (`σ.b ≤ i ∧ i ≤ σ.commit`): `catchUpWithBackend` (`bootstrap.go:759-819`)
      writes a `Save` (or a `SaveSnapshot` and a `Save`) otherwise. (b) is a coverage gap, not a discharged premise:
      the restart covers only the not-ahead image (`NewServerRAt.lean:16`); the ahead image is L1 (finding 1,
      `bootFixOf` and law 3).
A named law on the parameter `P`: discharged by whoever instantiates the custody `P.dirC` and the slot (proving-2's
`CompRN`/`compK`, M5/F-C1: it stays a hypothesis of `I_comp_laws` until `specCaseComp (compK)` is proved). G2 (the first
start's WAL store forms, open): the not-born arms' WAL side follows them. (S0 reshape, coordinator-E #84 7581368028) Arm
(ii)'s WAL side is `compArmII`: opened, the tie at every prefix a crash may keep of the current history (findings 1, 8:
catch-up's writes); not opened, the tie at `n.o.Hs` with the slot's quarter of the unchosen handle (R3, finding 3). Arm
(iii) holds that quarter and the slot's half of the not-born mark (finding 12); arm (iii′) (R9, finding 9) is a created
WAL (`compArmCreated`) with that half. (Finding 9 (a), coordinator-E #84 7583100036, 7584437000) **The not-born raft
state's receipt** `n.γrl`: arms (ii), (iii), (iii′) hold it whole and `false` (raft's initial state is the member
invariant's, `compX.unborn`'s left arm); `newRaftNode`'s write (iii′ → i, or ii → i) lends the state to raft's node
at a not-born member, the receipt set `true`, one half in `compX.unborn`, the other in arm (i), whose last conjunct is
the generation's birth mark `walBornG n.γbn` (born) or that half (not born). -/
abbrev compSrvCrash.law (C : MemberCl) (id : w64) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ P.srvK L N n -∗ token (GF := etcdDistGF) n.γs -∗ crashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      -- (finding 9 (a)) arm (i): born (the generation's birth mark), or not born with the receipt's other half (raft's
      -- initial state lent to raft's node at `newRaftNode`)
      (∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ P.walA L h.toWalA⌝ ∗
          ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗
          srvDurKeep γn id νk h ∗ srvWalKeep h ∗
          (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨ ghostVar n.γrl (1 : Qp).half true)) ∨
        -- (finding 9 (a), E #84 7584437000) arms (ii), (iii), (iii′) hold the receipt whole and unlent
        (∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
          compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false) ∨
        -- (S0 finding 12) arm (iii) holds the slot's half of the generation's not-born mark; (R3) the slot's quarter of the
        -- unchosen handle
        (∃ x : CrashNames, nodeCrashTok C.γ.cl id x ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗
          Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false) ∨
        -- (S0 R9, finding 9) arm (iii′): the WAL created (`Create`'s shot), raft not started
        (∃ (x : CrashNames) (h : WalH etcdDistGF), nodeCrashTok C.γ.cl id x ∗ compArmCreated n h ∗
          Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false))

/-- **The run's keep slot across a crash of a born member** (gap 2, ruled (b) by the coordinator 2026-12-09): as
`compSrvCrash.law`, with arm (iii) (the crash token alone, a member whose raft never started) dropped, under the
generation's birth mark `walBornG n.γbn` (the WAL helper's per-generation mark, 42fa3e4b63: minted only by
`walFresh_birth` and `walStoreR_alloc`, exclusive with `compWalLife`'s not-born arm's `walUnbornG`; `N.γwf`'s `walSaved`
is life-long and cannot be the premise), or ((P), 2026-12-09) its pending mark `walPendG n.γpn` (minted only by
`walFresh_pend`, the first `Save`'s write; it coexists with `walBornG`; `compWalLife_mark` reads either off the store's
lifecycle half at a pending or born phase). The mark is given back. (S0 finding 12, coordinator-E #84 7581368028) The
premise is any `Q` that refutes the slot's half of the not-born mark `walUnbornH n.γbn` (arm (iii)'s): `compWalLife_mark`
lends `walBornG n.γbn` once born, or at `.pending` `walPendG n.γpn` with the whole `walUnbornG n.γbn` (the store holds
both halves from `newRaftNode` on), so a slot still at arm (iii) is refuted and the law is satisfiable. A
named law on the parameter `P`, owned by the slot's owner (M5, beside `compSrvCrash.law`); its discharge follows the two
ways a member is born:
- born before this run: the boot came from an image and gave raft's durable state `raftState` to the code, which writes
  arm (ii) first (before anything that could crash past it);
- born in this run: the birth is the first `Save`'s sync, and `Save` is called only by raft's node after `newRaftNode`,
  so the code has already written arm (ii) or (i);
- pending: raft's node wrote the first `Save`, so it runs after `newRaftNode`: the code has already written arm (i) or
  (ii).
(B3, 2026-12-09) Arm (ii)'s WAL-open case carries the history `walHistH h Hs true` as `compSrvCrash.law`'s does.
(B4, 2026-12-09) Arm (ii)'s raft-state tie `StorageHoldsHF S σ0` (`σ0 = walRead n.o.Hs`) is `compSrvCrash.law`'s, and so
are its discharge's named premises (see there, with the Go lines): (a) `cfg.ForceNewCluster' = false` (`rfl` at
`memberCfgD`) and (b) the backend not ahead of the WAL (`σ.b ≤ i ∧ i ≤ σ.commit`). (b) is a coverage gap, not a
discharged premise: the restart covers only the not-ahead image (`NewServerRAt.lean:16`); the ahead image is L1
(finding 1, `bootFixOf` and law 3). (Finding 9 (a), coordinator-E #84 7584437000) Arms (i) and (ii) carry the receipt
as `compSrvCrash.law`'s do: at `.pending` (the first `Save` written, not synced) the member is not born and arm (i)
holds the receipt's half; `I_comp_crash` sends that case to `compCrashLent.law`. -/
abbrev compSrvBorn.law (C : MemberCl) (id : w64) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Q : IProp etcdDistGF),
    (Q ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ⊢ False) →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ Q -∗ P.srvK L N n -∗
      token (GF := etcdDistGF) n.γs -∗ crashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      Q ∗
      ((∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ P.walA L h.toWalA⌝ ∗
          ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗
          srvDurKeep γn id νk h ∗ srvWalKeep h ∗
          (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨ ghostVar n.γrl (1 : Qp).half true)) ∨
        (∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
          compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false)))

/-- (B-ii, F12 T6, #84 7579284874; f12-draft §2) **A born member's crash before `newRaftNode`** (slot arm (ii) of
`compSrvBorn.law`): raft's state `S` with its crash token and arm (ii)'s WAL side `compArmII` (its ties, S0 reshape)
(`compSrvBorn.law`'s key (c)), the WAL store's representation, the birth's exports, the data body and the WAL either
opened at the store's handle with its history or not opened, give the next generation's disk and protocol state. A
named law on `P` (its discharge: `compCrash_dataClosed` or `compCrash_walOpen`/`walRepR_born_crash`, then the data crash
and the image rebuild, as `compCrash_born`, at `ds' := .image` of the boot's image). (2a), deferred to M5 (E's ruling):
a member born in this run is not at arm (ii) (its birth is the first `Save`, after `newRaftNode`); until M5's comp slot
proves it, that case stays inside this law's hypotheses (`SCAFFOLD.md`'s open obligations). Its former open case
**L1** (catch-up's `Save`/`Sync`, `bootstrap.go:792-809`, when the backend is ahead of the WAL's commit; #92
7581960091) is now covered: a prefix read ahead of `S` is `compArmII`'s `bootFixOf` disjunct, which the premise
`raftBootFixC.law` (raft's boot law, crash form) moves `S` to (`bootFixOf_crash`; coordinator-E #84 7587415329,
approved 7587429808). (b) is a coverage gap, not a discharged premise: the restart covers only the not-ahead image
(`NewServerRAt.lean:16`); the ahead image is L1's, covered the same way. Its pure premises
`compWalA_crash.law P`, `receiptBound etcdDistGF ≤ 2 ^ 62` and `compKBRowsPre.law C id P` are the T6 premises
(coordinator-E #84 7583160309); `raftBootFixC.law` (at every generation's heap and crash instances) the lazy tie's. -/
abbrev compCrashPreRaft.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (N : CompN) (n : CompRN etcdDistGF) (w : WalAbs) (md : List w8)
    (da : DataAbs) (ph : Perennial.EtcdGrove.Robust.DataPh) (S : RaftState) (x : CrashNames),
    N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a →
    C.γ.snapLoc id = some N.c.γd → w.born →
    compWalA_crash.law P → receiptBound etcdDistGF ≤ 2 ^ 62 → compKBRowsPre.law C id P →
    (∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF)) →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberCrash.memberClusterFacts C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 4 -∗
      walRepR n.a n.γk n.γhw n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walSaved N.γwf md -∗ dataBorn N.c.γf -∗
      Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.at N.γkb) n.g da ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.at N.γkb) n.g -∗
      raftState C.γ.cl id S -∗ (letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS; nodeCrashTok C.γ.cl id x) -∗
      compArmII C id n S ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur),
        compDisk C cfg id P γm' L' ds' ∗ compProto (hG := ⟨G, atCtx L'⟩) C id γm' ds')

/-- (finding 9 (a), coordinator-E #84 7583100036, 7584437000; the second half's (b) is `raftState_init_of_fresh`,
`RaftInitFresh.lean`) **A not-born member's crash after `newRaftNode`** (slot arm (i) at its not-born form, any
not-born phase: before raft's first `Save`, or with it written and not synced, `.pending`): raft's durability keep at
the handle `h` (`srvDurKeep`, `srvWalKeep`, `walHdlS n.γhw h`), the receipt whole (the member invariant's lent half in
`compX.unborn` and arm (i)'s: `newRaftNode` lent `raftState init` to raft's node, `rnDurK_alloc_fresh`), the member
invariant's not-born halves (the store's halves of the not-born mark `compUnbornK n.γbn k`: at arm (i) the slot holds
none), the pending certificates, the data body and the WAL store's representation give the next generation's disk and
protocol state. Go (etcd fork `94728676f`): `newRaftNode` (`bootstrap.go:647`) runs before raft's first `Save`
(`raft.go:276`); before it nothing is sent (`raft.go:260-262,314-341`) and the WAL holds `Create`'s records only, so a
crash leaves an unsaved WAL, which the next start discards with the backend (`bootstrap.go:76-99`), and raft's state
comes back as `init` (`rnDurK_crash.law` at a prefix reading `walFresh`, `raftState_init_of_fresh`), in place of the
receipt. At `.pending` (the first `Save` written, not synced) whether its records are kept is the WAL's crash: kept,
the restart reads a born WAL holding raft's first durable state (`readyCrashEnter`; the member is born by the crash,
`dataBirthCrash`), so `ds'` is an image; lost, an unsaved WAL that the next start discards as before (`ds' = .fresh`).
A named law on `P` (its discharge: `rnDurK_crash.law`'s callback runs the WAL's crash of the lent arm, F12's
`compCreatedRow_crash` pattern, then `compCrash_born`/`dataBirthCrash` if the pending batch survives, or
`compCrash_unbornTail`; owner: F12 lead, M5 otherwise). It stays a hypothesis (`hCL`) of `I_comp_crash` until then.
(hKBnone (C′), change 2, E #84 7590316133) No `.none` witness premise: Go runs `newRaftNode` only after `wal.Create`
returned, so the phase is not `.none` (`I_comp_crash` refutes it at the lent arm). -/
abbrev compCrashLent.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (N : CompN) (n : CompRN etcdDistGF) (γn : SrvRaft)
    (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF)
    (w : WalAbs) (k : Perennial.EtcdGrove.Robust.WalFresh) (b : Perennial.EtcdGrove.Robust.DbFresh) (s : Bool)
    (d : DataAbs) (ph : Perennial.EtcdGrove.Robust.DataPh),
    N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn →
    C.γ.snapLoc id = some N.c.γd →
    w.fresh? = some k → Perennial.EtcdGrove.Robust.phaseOk P.cl.C k b →
    γn.cl = C.γ.cl → P.walA L h.toWalA → h.toWalA = n.a →
    compWalA_crash.law P → receiptBound etcdDistGF ≤ 2 ^ 62 →
    (∀ L0 : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩)) →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberCrash.memberClusterFacts C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 4 -∗
      walRepR n.a n.γk n.γhw n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g n.γrl).unborn -∗
      ghostVar n.γrl (1 : Qp).half true -∗
      Perennial.EtcdGrove.Robust.walRmB n.γds s -∗ phaseTie (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) n.γnm n.γhw s k b -∗
      pendingCerts (compX C id N.c n.g n.γrl) N.γwf N.c.γf k -∗
      compUnbornK n.γbn k -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.at N.γkb) n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.at N.γkb) n.g -∗
      Perennial.EtcdGrove.Robust.walHdlS n.γhw h -∗ srvDurKeep γn id νk h -∗ srvWalKeep h ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur),
        compDisk C cfg id P γm' L' ds' ∗ compProto (hG := ⟨G, atCtx L'⟩) C id γm' ds')

/-- **The first start's boot log marshals** (`slot_boot`'s `hm`, the H7 lead's ruling 2026-12-09): at every
generation's heap, `proto.Marshal`'s contract gives the boot log's marshalling. `I_slot_laws`' caller supplies it. -/
abbrev compBootMarshal.law (C : MemberCl) : Prop :=
  ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto ⊢
      bootMarshal (GF := etcdDistGF) C.ps C.ctxs C.bl

/-- **The first start's custody** (gap 3, the H7 lead's ruling 2026-12-09: `memBootF`'s custody half, a law on `P` on
the M5 list beside its image-arm twin's custody rows in `memBootR.law`; P-C6 accepted 2026-12-09 with its three
rulings): at a first start's boot, the rows the custody's `.fresh` arm takes give the run's keep slot `P.srvK` at a name
`γs` it allocates, with its token, and the directory's custody `P.dirC` at `.fresh` at the cluster's contexts, at code's
request names `ρ` (raft's at the registry `r`). The rows: the WAL area's leftovers `compLeftAK` (`compDiskF`'s last
disjunct less the area's crash token, which the boot gives the WAL store, and the data directory's rows, `dataBootF`'s), the node's boot token, the vacancy, the registry at `r`, empty,
code's WAL witness at the fresh phase before `Create` (`walRWF … none`: its half of the store's abstract state and of
the handle's one-shot) and the data store's client side `dataCodeF`. Not `raftState init` nor the snapshot map (P-C6
point 2: they stay in `memberInvR`'s not-born arm; `newRaftNode` opens it). Owned by whoever instantiates the custody
(proving-2's `compK`). -/
abbrev memBootFK.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (ρ : ReqNames) (r : GName) (w : WalAbs)
    (d : DataAbs),
    N.c.dd = cfg.DataDir' → memberNmOk C.γk ρ → ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ →
    ρ.rd.kv.au = false → d.pend = none →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ (⌜d.db = none ∨ ∃ D, d.db = some D ∧ Perennial.EtcdGrove.bkImage.bkPreImage D⌝ ∨
          -- (#92 H7-gnm, fix (A), applied by H7 2026-12-09) the WAL disjunct: the store's named mark (`walBootF`
          -- mints it on a durably named blank WAL), which `Exist`'s `false` pin refutes (`walCheckedF_noMark`)
          iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark n.γnm i)) -∗
      compLeftAK n.a N.c.dd -∗ nodeBoot C.γ.cl srvClusterN C.γ.vs C.ctxs id -∗
      nodeVacant C.γ.cl id -∗
      ghostMapAuth r 1 (∅ : GMap Loc MemStorNamesRec) -∗
      Perennial.EtcdGrove.Robust.walRWF n.γw n.γk n.γhw w none -∗
      Perennial.EtcdGrove.Robust.dataCodeF N.c n.g d -∗
      -- (S0 finding 12) the run's keep slot's half of the not-born mark (`compWalStore_first`'s); (R3) its quarter of
      -- the unchosen handle
      Perennial.EtcdGrove.Robust.walUnbornH n.γbn -∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw -∗
      -- (finding 9 (a), E #84 7584437000) the not-born raft state's receipt, whole and unlent (the boot allocates it
      -- beside the member invariant; `compSWAlloc.law` puts it in arm (iii))
      ghostVar n.γrl (1 : Qp) false -∗
      -- (S0a) a credit for the slot's allocation (`compSWAlloc.law`'s; `I_comp_boot_fresh` has `£ 4`)
      £ 1
      ={⊤ \ ↑memberRobustN}=∗
      ∃ γs : GName, P.srvK L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗
        P.dirC L N { n with γs := γs } ρ (.fresh C.ctxs))

/-! ### (2) boot's `.fresh` arm: the pieces (#92 item 4) -/

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
