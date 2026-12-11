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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompFirst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRestCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTakeRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashCreated
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataBootF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BrHist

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
  have h1 := hm.1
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

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- `I_comp` at member `i` of a deployment, at the start's names and bootstrap log. -/
abbrev I_compD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI etcdDistGF :=
  I_comp (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P

/-- **The restart's parameters at `I_comp`'s WAL representation** (P-C1): `RestartComp.lean`'s `RestartP` with the WAL
store's restart representation `walRepR` at the generation's heap; the clients' sides `Wc`, `Dc` stay M4-A's and M4-B's
(opaque). At it `compKeepX`/`compCodeX` are `compKeep`/`compCode` (`rfl`). -/
abbrev compRP (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF) : RestartP where
  Rw L a γk γhw γhw2 γnm γds := walRepR (hG := ⟨G, atCtx L⟩) a γk γhw γhw2 γnm γds
  Wc := Wc
  Dc := Dc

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
  -- opened, at the current handle (the first open's, or catch-up's reopen's, `γhw2`)
  -- (#92 (C), E OK 7615988469) the history, its synced mark and the tie in the crash-stable `brHInv` (`BrHist.lean`),
  -- with its token: catch-up's records reach it from the WAL ops' atomic updates, which give no `notCrashed`
  iprop((∃ (h : WalH etcdDistGF) (γH γtk : GName), ⌜h.toWalA = n.a⌝ ∗
      Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗ srvWalKeep h ∗
      brHInv C.γ.cl S h γH γtk ∗ token (GF := etcdDistGF) γtk) ∨
    -- (4(b), the Close-to-reopen window, bootstrap.go:812-817) catch-up's case (B) closed the first handle `h` after
    -- its `Sync`: the whole history `Hs` is synced and kept (the store's open arm at `h`, `walRep h` at its closed
    -- disjunct), the tie at `Hs`, the second one-shot unshot (the slot's quarter)
    (∃ (h : WalH etcdDistGF) (Hs : WalHist), ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ srvWalKeep h ∗ walClosedAt h Hs ∗
      ∃ σ0 : StorContents, ⌜walRead Hs = some σ0⌝ ∗ (wal.crashImageR C.γ.cl S σ0 ∨ bootFixOf C.γ.cl S σ0)) ∨
    -- not opened (unchanged, with the second one-shot's quarter)
    (⌜∀ σ0 : StorContents, walRead n.o.Hs = some σ0 → StorageHoldsHF S σ0⌝ ∗
      -- (F12 T6 (c), #84 7579284874) the WAL's crash image at the boot's history (the slot writes it at a restart from
      -- `compRestI`), for `compCrashPreRaft.law`
      (∃ σ0 : StorContents, ⌜walRead n.o.Hs = some σ0⌝ ∗ wal.crashImageR C.γ.cl S σ0) ∗
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw2))

/-- (#92 (C), E OK 7615988469 Q2) **Arm (ii)'s WAL side at its stage `st`** (the slot's half of `s0BrN`'s ghost names
it): `.closed`, `compArmII`'s not-opened arm; `.opened γH`, its opened arm with the history's view at `γH`; `.shut Hs`,
its Close-to-reopen arm at `Hs`. Each gives `compArmII` (`compArmIIAt_arm`). -/
def compArmIIAt [HeapGS .hasLC etcdDistGF] (C : MemberCl) (id : w64) (n : CompRN etcdDistGF) (S : RaftState) :
    BrSt → IProp etcdDistGF
  | .closed => iprop(⌜∀ σ0 : StorContents, walRead n.o.Hs = some σ0 → StorageHoldsHF S σ0⌝ ∗
      (∃ σ0 : StorContents, ⌜walRead n.o.Hs = some σ0⌝ ∗ wal.crashImageR C.γ.cl S σ0) ∗
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw2)
  | .opened γH => iprop(∃ (h : WalH etcdDistGF) (γtk : GName), ⌜h.toWalA = n.a⌝ ∗
      Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗ srvWalKeep h ∗
      brHInv C.γ.cl S h γH γtk ∗ token (GF := etcdDistGF) γtk)
  | .shut Hs => iprop(∃ h : WalH etcdDistGF, ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ srvWalKeep h ∗ walClosedAt h Hs ∗
      ∃ σ0 : StorContents, ⌜walRead Hs = some σ0⌝ ∗ (wal.crashImageR C.γ.cl S σ0 ∨ bootFixOf C.γ.cl S σ0))

/-- Arm (ii)'s WAL side at a stage is `compArmII`. -/
theorem compArmIIAt_arm [HeapGS .hasLC etcdDistGF] (C : MemberCl) (id : w64) (n : CompRN etcdDistGF)
    (S : RaftState) (st : BrSt) : compArmIIAt C id n S st ⊢ compArmII C id n S := by
  cases st with
  | closed =>
    unfold compArmIIAt compArmII
    iintro H; iright; iright; iexact H
  | opened γH =>
    unfold compArmIIAt compArmII
    iintro ⟨%h, %γtk, H⟩; ileft; iexists h, γH, γtk; iexact H
  | shut Hs =>
    unfold compArmIIAt compArmII
    iintro ⟨%h, H⟩; iright; ileft; iexists h, Hs; iexact H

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
      (∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ γn.snapLoc id = C.γ.snapLoc id ∧ P.walA L h.toWalA⌝ ∗
          ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗
          srvDurKeep γn id νk h ∗ srvWalKeep h ∗
          (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨
            Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ ghostVar n.γrl (1 : Qp).half true)) ∨
        -- (finding 9 (a), E #84 7584437000) arms (ii), (iii), (iii′) hold the receipt whole and unlent
        (∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
          compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false) ∨
        -- (S0 finding 12) arm (iii) holds the slot's half of the generation's not-born mark; (R3) the slot's quarter of the
        -- unchosen handle
        (∃ x : CrashNames, nodeCrashTok C.γ.cl id x ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗
          Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false) ∨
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
      ((∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ γn.snapLoc id = C.γ.snapLoc id ∧ P.walA L h.toWalA⌝ ∗
          ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗
          srvDurKeep γn id νk h ∗ srvWalKeep h ∗
          (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨
            Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ ghostVar n.γrl (1 : Qp).half true)) ∨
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
      walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walSaved N.γwf md -∗ dataBorn N.c.γf -∗
      -- (#92 P15 (i-a), E #92 7616260380) the born member invariant's shot side, for the image disk's row
      P.cl.KBshot N.γkb -∗
      Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g da ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g -∗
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
    -- (#92 n4b, T6) raft's names' snapshot location the member's (arm (i)'s tie), for the image outcome's dangling row
    γn.snapLoc id = C.γ.snapLoc id →
    compWalA_crash.law P → receiptBound etcdDistGF ≤ 2 ^ 62 →
    (∀ L0 : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩)) →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberCrash.memberClusterFacts C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 4 -∗
      walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g n.γrl).unborn -∗
      ghostVar n.γrl (1 : Qp).half true -∗
      Perennial.EtcdGrove.Robust.walRmB n.γds s -∗ phaseTie (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) n.γnm n.γhw s k b -∗
      pendingCerts (compX C id N.c n.g n.γrl) N.γwf N.c.γf k -∗
      compUnbornK n.γbn k -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g -∗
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
(proving-2's `compK`). (#92 7607355847, P1) It also takes the two stores, the WAL area and the member invariant at
`n`, persistent, which the custody's `.fresh` arm now names (`compKCtx`). -/
abbrev memBootFK.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (ρ : ReqNames) (r : GName) (w : WalAbs)
    (d : DataAbs) (γt γtw γtm : GName),
    N.c.dd = cfg.DataDir' → memberNmOk C.γk ρ → ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ →
    ρ.rd.kv.au = false → d.pend = none →
    -- (#92 P8 extension, 7608547864) the data store's snapshot map is the member's (`compKCtx`'s, `hsl` at the boot)
    C.γ.snapLoc id = some N.c.γd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ (⌜d.db = none ∨ ∃ D, d.db = some D ∧ Perennial.EtcdGrove.bkImage.bkPreImage D⌝ ∨
          -- (#92 H7-gnm, fix (A), applied by H7 2026-12-09) the WAL disjunct: the store's named mark (`walBootF`
          -- mints it on a durably named blank WAL), which `Exist`'s `false` pin refutes (`walCheckedF_noMark`)
          iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark n.γnm i)) -∗
      compLeftAK n.a N.c.dd -∗ nodeBoot C.γ.cl srvClusterN C.γ.vs C.ctxs id -∗
      nodeVacant C.γ.cl id -∗
      ghostMapAuth r 1 (∅ : GMap Loc MemStorNamesRec) -∗
      Perennial.EtcdGrove.Robust.walRWF n.γw n.γk n.γhw n.γhw2 w none -∗
      Perennial.EtcdGrove.Robust.dataCodeF N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d -∗
      -- (S0 finding 12) the run's keep slot's half of the not-born mark (`compWalStore_first`'s); (R3) its quarter of
      -- the unchosen handle
      Perennial.EtcdGrove.Robust.walUnbornH n.γbn -∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw -∗
      -- (4(b), H1) and of the second one-shot
      Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 -∗
      -- (finding 9 (a), E #84 7584437000) the not-born raft state's receipt, whole and unlent (the boot allocates it
      -- beside the member invariant; `compSWAlloc.law` puts it in arm (iii))
      ghostVar n.γrl (1 : Qp) false -∗
      -- (#92 D28 (1) C4, E #92 7612950559) the run's floors' authorities at `0` (`I_comp_boot_fresh` allocates them
      -- with `n`): what the first start's payload's image arm holds once born (`srvKB`'s `γpf` authority, M5)
      monoNatAuthOwn n.γq 1 0 -∗ monoNatAuthOwn n.γpf 1 0 -∗
      -- (#92 P15 option 2 + 3, E #92 7615977442) the run's payload phase's authority at `0` (with `γpf`'s, the key's
      -- fresh authorities `P.cl.Pk`, which the custody routes to code's first open, `DataCl.Rk0`)
      monoNatAuthOwn n.γph 1 0 -∗
      -- (S0a) a credit for the slot's allocation (`compSWAlloc.law`'s; `I_comp_boot_fresh` has `£ 4`)
      £ 1 -∗
      -- (#92 P15 F-d, E #92 7615595371) the first open's three credits, for the custody's `.fresh` arm
      £ 3 -∗
      -- (#92 7607355847, P1) the stores, the WAL area and the member invariant at `n`, persistent (the boot's `keep`
      -- names them), for the custody's `.fresh` arm (`compK`'s `compKCtx`)
      Perennial.EtcdGrove.Robust.isDataStore N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt -∗
      Perennial.EtcdGrove.Robust.walStore (L := atCtx L) Perennial.EtcdGrove.Robust.walStoreN n.γw
        (fun w' => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w' ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w')) (token (GF := etcdDistGF) γtw) -∗
      Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      memberInvR (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γtm n.γnm n.γhw n.γds
      ={⊤ \ ↑memberRobustN}=∗
      ∃ γs : GName, P.srvK L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗
        P.dirC L N { n with γs := γs } ρ (.fresh C.ctxs))

/-- **(1) first**: the start's share and the machine's file start give the components at rest at
`.fresh` (no WAL, no data directory: `walRepC`'s `none`, `dataIdleFresh`'s `member`-less arm), the lifecycles
allocated at `(.none, .absent)`, the first start's non-area rows and `slotProto .fresh`. It must also give `compDiskF`'s
geometry `compGeo N.c a` (G1-G5; the slot's `hrne`, `hrR`, `hdir`'s `InArea`, `hsd`'s `cleanAbsPath`, `hfit`, from
`memberDistFacts`/`configRepr`). Proved (H7-first): `CompFirst.lean`'s `I_comp_first_X`, at a well-formed deployment
with auth off and a receipt bound up to `etcdSteps` (gap 4: A′'s `Hd`, `Hcls.1`, `Hrb`), over `compWalA_first.law`. -/
theorem I_comp_first (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (Hd : d.WellFormed) (Hauth : d.cfg.auth = false) (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (hWAF : compWalA_first.law (memberCfgD d i) P) :
    MemberDiskI.first.law (I_compD c d boot i P) c d boot i :=
  I_comp_first_X c d boot i P Hd Hauth Hrb hWAF

/-! ### (2) boot's `.fresh` arm: the pieces (#92 item 4) -/

/-- The data directory's path fits (G5's snapshot file paths, `snapDirOf_cleanAbs`): what `dataDirs` states. -/
theorem compGeo_ddLen (c : DataN) (a : WalA etcdDistGF) (h : compGeo c a) : c.dd.length < 4096 := by
  obtain ⟨-, -, -, hcl, hfit, -⟩ := h
  have h1 := (hfit (W64 0)).1
  rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)] at h1
  simp only [snap.snapDBPath, Fs.child, List.length_append, List.length_cons] at h1
  omega

/-- A fresh WAL's `.none` phase at the member's stage: at no WAL it is the member's (`k = .none`); at a blank WAL
(`made md [] 0`) the boot's WAL store gives it when the WAL is not named (`compWalStore_first`'s left disjunct). -/
theorem compBoot_phaseNone (C : Perennial.EtcdGrove.Robust.CoupleCtx) (w : WalAbs) (k : Perennial.EtcdGrove.Robust.WalFresh)
    (b : Perennial.EtcdGrove.Robust.DbFresh) (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md)
    (hph : Perennial.EtcdGrove.Robust.phaseOk C k b) (hm0 : ∀ md m, w = .made md [] m → m = 0)
    (himp : (∃ md, w = .made md [] 0) → Perennial.EtcdGrove.Robust.phaseOk C .none b) :
    Perennial.EtcdGrove.Robust.phaseOk C .none b := by
  rcases w with _ | ⟨md, _ | ⟨e, H⟩, m⟩
  · simp only [WalAbs.fresh?, Option.some.injEq] at hk; subst hk; exact hph
  · exact himp ⟨md, by rw [hm0 md m rfl]⟩
  · rcases m with _ | m
    · simp only [WalAbs.fresh?, Option.some.injEq] at hk; subst hk; exact absurd rfl (hnp md)
    · simp [WalAbs.fresh?] at hk

/-- (gap 3, `compPreCreate.law`) **`memBootFK.law`'s tie from the member's stage**: at a `.none` phase the stage tied to
the data at rest leaves no backend or a `CreateMetaBucket` image. -/
theorem compBootTie_pre (C : Perennial.EtcdGrove.Robust.CoupleCtx) (d : DataAbs) (b : Perennial.EtcdGrove.Robust.DbFresh)
    (hph : Perennial.EtcdGrove.Robust.phaseOk C .none b) (ht : Perennial.EtcdGrove.Robust.freshTie C d b)
    (hPC : ∀ D, C.preCreate D → Perennial.EtcdGrove.bkImage.bkPreImage D) :
    d.db = none ∨ ∃ D, d.db = some D ∧ Perennial.EtcdGrove.bkImage.bkPreImage D := by
  cases b with
  | absent => exact .inl ht.1
  | stage D =>
    obtain ⟨hs, -, hpre, -⟩ := ht
    obtain ⟨D0, h0⟩ := Option.isSome_iff_exists.1 hs
    exact .inr ⟨D0, h0, hPC _ (hpre hph D0 (.inl h0))⟩

/-- A WAL at rest in `walRepCF`'s form with no record is at its `m = 0` (`walRepCF`'s `made md [] m` arm). -/
theorem walRepCF_m0 (L : GooseLocalGS etcdDistGF) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (b : Perennial.EtcdGrove.Robust.DbFresh) (a : WalA etcdDistGF) (w : WalAbs) :
    walRepCF (hG := ⟨G, atCtx L⟩) C KBn KBs b a w ⊢
      walRepCF (hG := ⟨G, atCtx L⟩) C KBn KBs b a w ∗ ⌜∀ md m, w = .made md [] m → m = 0⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  rcases w with _ | ⟨md, _ | ⟨e, H⟩, m⟩
  · iintro H; iframe H; ipureintro; intro _ _ h; cases h
  · simp only [walRepCF]
    iintro ⟨%hm, H⟩
    isplitl [H]
    · iframe H; ipureintro; exact hm
    · ipureintro; intro md' m' h; cases h; exact hm
  · iintro H; iframe H; ipureintro; intro _ _ h; cases h

theorem osShN_sub_robustMask : (↑Fs.osShN : CoPset) ⊆ ⊤ \ ↑memberRobustN := by
  unfold Fs.osShN memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "osfsShared" ≠ "etcdMemberRobust") p ⟨hp, h'⟩⟩

/-- **(2) boot's `.fresh` arm** (#92 item 4): the stores allocated over the disk at rest, in seven steps.
1. `compLeft_split`: the leftovers to the WAL area's crash token, the data directory's rows and the area's `compLeftAK`;
2. `compCodeRows_first`: code's rows (raft's log invariant, the request ids, the KV member at request names `ρ`), the
   node's boot token, the protocol state back, and the keep's ids row's facts;
3. `compWalStore_first`: the WAL store at the window token's name `γwt` (allocated here), code's witness, and the tie
   (no WAL named, so the backend is at a phase `.none` admits; or the named mark);
4. `dataBootF_rows` (`dataBootF`; `member/snap` left by a crash: `dataBootF_snapLeft`, OPEN, gap 4): the data store at
   `.first`, code's `dataCodeF`, the member's lifecycle half and the snapshot map's authority back;
5. `compMemberInv_first`: the member invariant at its not-born arm (`compX.unborn`: `raftState init` and the map);
6. `memBootFK.law`: the custody at `.fresh` and the run's keep slot, its tie from step 3 with `compBootTie_pre` (gap 3,
   `hPC`);
7. code and keep assembled.
Over mvcc's names law `hnn` (code's environment's mvcc names, as `slot_boot`'s; a linking caller passes
`mvccApi_names_nonempty_law_holds`). -/
theorem I_comp_boot_fresh (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (Hcok : memberClOk C) (hm : compBootMarshal.law C)
    (hMF : memBootFK.law C cfg id P) (hPC : compPreCreate.law P) (hnn : mvcc.api.names_nonempty.law)
    (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L .fresh -∗ (I_comp C cfg id P).proto γm L .fresh -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_comp C cfg id P).code γm L .fresh ∗ (I_comp C cfg id P).keep γm L) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have γmv : mvcc.api.MvccName := Classical.choice hnn.1
  simp only [compDisk, compProto]
  iintro #Hpp #Hcf #Hnb0 Hd Hp Hlc4 Hnc
  iunfold compDiskF at Hd
  icases Hd with ⟨%N, %a, %w, %d, %k, %b, %hp, Hrep, #Hai, #HosD, #HabD, Hf1, Hf2, Hidle, Hcar, Hdf, Hrf, Hrows⟩
  obtain ⟨hdd, hwa, hR, hgeo, hsl, hrw, habs, hk, hnp, hph, hft⟩ := hp
  have hgeo0 := hgeo
  obtain ⟨hne, hr, hia, hcl, hfit, hpa0⟩ := hgeo0
  have hlen : N.c.dd.length < 4096 := compGeo_ddLen N.c a hgeo
  have hext : a.ext = etcdFsSemStall := a.has.sem_eq.symm.trans etcdNetExts_hasFs.sem_eq
  icases walRepCF_m0 L P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b a w $$ Hrep with ⟨Hrep, %hm0⟩
  -- (1) the leftovers
  icases compLeft_split (hG := ⟨G, atCtx L⟩) a hext N.c.dd $$ Hrows with ⟨Htk, Hdr, Hak⟩
  -- (2) code's rows; the protocol state back
  ihave #Hbm := hm L $$ Hpp
  imod compCodeRows_first C id Hcok γmv L γm $$ Hbm Hcf Hrf Hp
    with ⟨%ρ, %E₀, %hρ, Hsrl, Hids, Hkv, Hnb, Hp, %hpok, Hpi, Hnbg⟩
  iunfold compProtoF at Hp
  icases Hp with ⟨Hrs, Hnv, Hreg⟩
  -- (3) the WAL store
  imod token_alloc (GF := etcdDistGF) with ⟨%γwt, Hwt⟩
  icases walRepCF_boot P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b a w $$ Hrep with ⟨Hpo0, Hrep⟩
  ihave #Hpo : Perennial.EtcdGrove.Robust.walPreOk a $$ [Hpo0]
  · icases Hpo0 with (%hb | #Hpo)
    · exfalso
      obtain ⟨md, c, H, m, rfl⟩ := hb
      cases m with
      | zero => simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk; exact hnp _ hk.symm
      | succ m => simp [Perennial.EtcdGrove.Robust.WalAbs.fresh?] at hk
    · iexact Hpo
  imod compWalStore_first P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b a N.γwf γwt (⊤ \ ↑memberRobustN) w k hk hnp $$ [Hrep Htk Hf1]
    with ⟨%γbn, %γpn, %γtw, %γw, %γk, %γhw, %γhw2, %γnm, %γds, #Hws, Htw, Hrw, Htie, Hrn, Hub, Hhq, Hhq2⟩
  · iframe Htk Hf1 Hpo
    iexact Hrep
  -- (F12 T6) the tie twice: for the member invariant's unsaved WAL's tie (5), with the lineage witness ((hKBnone
  -- (C′)), and the custody's (6)
  ihave Htie2 : iprop((⌜(∃ md, w = .made md [] 0) → Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∨
      ∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark (GF := etcdDistGF) γnm i) ∗
      ((⌜∃ md, k = .unsaved md⌝ ∗ (∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark (GF := etcdDistGF) γnm i) ∗
          P.cl.KBshot N.γkb) ∨
        (⌜(∃ md, w = .made md [] 0) → Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗ (P.cl.at N.γkb).KBnone))) $$ [Htie]
  · icases Htie with (⟨%hku, ⟨%i, #Hm⟩, HKs⟩ | ⟨%hP, HKn⟩)
    · isplitr
      · iright; iexists i; iexact Hm
      ileft
      iframe HKs
      isplitr; · ipureintro; exact hku
      iexists i; iexact Hm
    · isplitr
      · ileft; ipureintro; exact hP
      iright
      iframe HKn
      ipureintro; exact hP
  icases Htie2 with ⟨Htie, Htie0⟩
  have hk0 : ∀ md, k = .unsaved md → w = .made md [] 0 := by
    intro md hkm
    subst hkm
    rcases w with _ | ⟨md', _ | ⟨e, H⟩, m⟩
    · simp [WalAbs.fresh?] at hk
    · simp only [WalAbs.fresh?, Option.some.injEq] at hk
      injection hk with hk
      subst hk
      rw [hm0 _ m rfl]
    · rcases m with _ | m <;> simp [WalAbs.fresh?] at hk
  -- (#92 D28 (1) C1/C4) the run's floors, fresh at `0` (their authorities to the member boot, `memBootFK.law`)
  imod mono_nat_own_alloc (GF := etcdDistGF) 0 with ⟨%γq, Hqa, -⟩
  imod mono_nat_own_alloc (GF := etcdDistGF) 0 with ⟨%γpf, Hpfa, -⟩
  -- (#92 P15 option 2 + 3) the run's payload phase, fresh at `0`
  imod mono_nat_own_alloc (GF := etcdDistGF) 0 with ⟨%γph, Hpha, -⟩
  -- (4) the data store, at the generation's client: keyed by the run's names (`atK`; κ's writer the run's `ρ`)
  ihave #Hsi := walAreaInv_shared L a hext $$ Hai
  ihave Hidle := (dataIdle_atK P.cl N.γkb (P.cl.keyOf C.γ ρ γq γpf γph) L N.c false d).2 $$ Hidle
  ihave Hcar := (dataCarry_atK P.cl N.γkb (P.cl.keyOf C.γ ρ γq γpf γph) L N.c false d).2 $$ Hcar
  imod (Perennial.EtcdGrove.Robust.dataBootF_rows L N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ ρ γq γpf γph)) d b (⊤ \ ↑memberRobustN) γbn γpn γwt
      osShN_sub_robustMask etcdFsNoErr hrw hcl hlen hft) $$ Hidle Hcar Hdf [] [Hdr] HosD HabD Hwt with HO
  · rw [hR]; iexact Hsi
  · rw [hR]; iexact Hdr
  iunfold Perennial.EtcdGrove.Robust.dataBootFOut at HO
  icases HO with ⟨%γt, %g, %hgn, #Hdst, Htt, Hdc, Hdf, Hmap, %hpend⟩
  obtain ⟨hgb, hgp, hgw⟩ := hgn
  subst hgw
  -- (5) the member invariant; (finding 9 (a)) the not-born raft state's receipt, whole and unlent, for the slot
  imod ghostVar_alloc (GF := etcdDistGF) false with ⟨%γrl, Hrl⟩
  ihave Hun : iprop((raftState C.γ.cl id RaftState.init ∨ ghostVar γrl (1 : Qp).half true) ∗
      ∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗
      (ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, Perennial.EtcdGrove.Robust.dataPin g.γps γk)) $$ [Hrs Hmap]
  · isplitl [Hrs]; · ileft; iexact Hrs
    iexists N.c.γd
    isplitr; · ipureintro; exact hsl
    iexact Hmap
  ihave Hti := compTie_first C id N.c g γrl P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) γnm γhw w k b hk0 hnp $$ Htie0
  imod compMemberInv_first (compX C id N.c g γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γnm γhw γds (⊤ \ ↑memberRobustN) k b hph hnp
      $$ [Hf2 Hdf Hun Hrn Hti] with ⟨%γtm, Hmi, Htm⟩
  · isplitl [Hf2]; · iExactEq Hf2; rfl
    isplitl [Hdf]; · iExactEq Hdf; rfl
    isplitl [Hun]; · iExactEq Hun; rfl
    isplitl [Hrn]
    · ihave Hrn' := (Perennial.EtcdGrove.Robust.walRmB_false (GF := etcdDistGF) γds).2 $$ Hrn
      iExactEq Hrn'; rfl
    iexact Hti
  -- (6) the custody and the run's keep slot (the tie: gap 3)
  ihave Htie' : iprop(⌜d.db = none ∨ ∃ D, d.db = some D ∧ Perennial.EtcdGrove.bkImage.bkPreImage D⌝ ∨
      ∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i) $$ [Htie]
  · icases Htie with (%himp | Hn)
    · ileft; ipureintro
      exact compBootTie_pre P.cl.C d b (compBoot_phaseNone P.cl.C w k b hk hnp hph hm0 himp) hft hPC
    · iright; iexact Hn
  let o0 : Perennial.EtcdGrove.Robust.WalRPh := ⟨w, 0, [], false, (W64 0, W64 0)⟩
  let n0 : CompRN etcdDistGF := ⟨a, γw, γk, γhw, γhw2, γnm, γds, o0, g, γw, γbn, γpn, γrl, ρ, γq, γpf, γph⟩
  -- (S0a) the slot allocation's credit, from the boot's £ 4
  icases (lc_split (n := 1) (m := 3)).1 $$ Hlc4 with ⟨Hl1, Hl3⟩
  ihave #Hmi' : memberInvR (compX C id N.c n0.g n0.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γtm n0.γnm n0.γhw n0.γds $$ [Hmi]
  · iExactEq Hmi; rfl
  imod (hMF L N n0 ρ γm w d γt γtw γtm hdd hρ.1 hρ.2.1 hρ.2.2 hpend hsl) $$ Htie' Hak Hnb Hnv Hreg Hrw Hdc Hub Hhq Hhq2
      Hrl Hqa Hpfa Hpha Hl1 Hl3 [] [] [] Hmi'
    with ⟨%γs, Hsk, Hts, Hdir⟩
  · iExactEq Hdst; rfl
  · iExactEq Hws; rfl
  · iExactEq Hai; rfl
  -- (7) code and keep
  imodintro
  iframe Hnc
  isplitl [Hdir Hsrl Hids Hkv]
  · iunfold compCode
    iexists N, { n0 with γs := γs }, γt, γtw, γm, DirState.fresh C.ctxs, ρ, E₀
    isplitr
    · ipureintro
      exact ⟨hdd, rfl, hρ.1, trivial, hρ.2.1, hρ.2.2⟩
    isplitr
    · iExactEq Hdst; rfl
    isplitr
    · iExactEq Hws; rfl
    isplitr
    · iExactEq Hai; rfl
    iframe Hdir Hsrl Hids Hkv
  · iunfold compKeep
    isplitr
    · iunfold memberCrash.memberClusterFacts; iexact Hcf
    iexists N, { n0 with γs := γs }, γt, γtw, γtm
    isplitr
    · ipureintro; exact ⟨hdd, hwa, hR, hgeo, hgb, hgp⟩
    isplitr
    · iExactEq Hdst; rfl
    isplitl [Htt]
    · iexact Htt
    isplitr
    · iExactEq Hws; rfl
    isplitr
    · iExactEq Hai; rfl
    isplitl [Hpi Hnbg]
    · iunfold compIdsK
      isplitr; · ipureintro; exact hsl
      iright
      iframe Hpi Hnbg
      ipureintro; exact hpok
    iframe Htw Htm Hsk Hts
    iExactEq Hmi'; rfl

/-- (2) boot's `.image w` arm: `RestartComp.lean`'s `I_comp_boot_image_X` at `compRP`, over its three restart laws
(M4-A's WAL store allocation, M4-B's data store's, the member's boot at an image). -/
theorem I_comp_boot_image (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (hW : walBootR.law (compRP Wc Dc)) (hD : dataBootR.law (compRP Wc Dc) P)
    (hM : memBootR.law (compRP Wc Dc) C cfg id P) (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L (.image w) -∗ (I_comp C cfg id P).proto γm L (.image w) -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_comp C cfg id P).code γm L (.image w) ∗
        (I_comp C cfg id P).keep γm L) :=
  I_comp_boot_image_X (compRP Wc Dc) C cfg id P hW hD hM w L γm

/-- **(2) boot**, by the abstract state's case (the two arms above). -/
theorem I_comp_boot (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hW : walBootR.law (compRP Wc Dc)) (hD : dataBootR.law (compRP Wc Dc) P)
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P)
    (Hcok : memberClOk (memberClD c d boot)) (hm : compBootMarshal.law (memberClD c d boot))
    (hMF : memBootFK.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P) (hPC : compPreCreate.law P)
    (hnn : mvcc.api.names_nonempty.law) :
    MemberDiskI.boot.law (I_compD c d boot i P) (memberClD c d boot) (memberIdD d i) := by
  intro L γm ds
  cases ds with
  | fresh => exact I_comp_boot_fresh _ _ _ P Hcok hm hMF hPC hnn L γm
  | image w => exact I_comp_boot_image Wc Dc _ _ _ P hW hD hM w L γm

/-- **(3) crash** (`sorry`): the stores' crash laws (`walRep_crash`, `dataBody_crash`) under the keep's tokens, the
member invariant's crash (its not-born arm's halves, or the birth's persistent exports), raft's (the run's keep slot,
`compSrvCrash.law`: `rnDurK_crash.law` with `WalBornCrash` for a born member, `nodeCrash` otherwise), at the abstract
state the components' outcomes give (`absOf`). Over the named laws `compSrvCrash.law`, `compKBRows.law` (the data rows of
an image), `rnDurK_crash.law`, `compWalA_crash.law` (the WAL area at the next generation) and (F12 T6)
`compCrashPreRaft.law` (a born member's crash before `newRaftNode`); a birth by the crash is `DataCrash.lean`'s proved `dataBirthCrash`; its credits are the law's
`£ crashCredits` (F10). -/
theorem I_comp_crash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i) P)
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i) P)
    (hR : ∀ L : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i) P)
    (hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P)
    (hWA : compWalA_crash.law P) (hRB : receiptBound etcdDistGF ≤ 2 ^ 62)
    (hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i) P)
    (hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF))
    (hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P) :
    MemberDiskI.crash.law (I_compD c d boot i P) etcdCQ := by
  intro L L' V' γm hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst lc lc'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨hRB⟩
  have hfs : ∃ cx, backend.theFs etcdDistGF = some cx := ⟨_, backend.theFs_eq etcdDistGF (ne := etcdFsNoErr)⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hos
  icases (lc_split (n := 1) (m := 4)).1 $$ Hlc with ⟨Hl1, Hl4⟩
  imod compCrash_open (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm ⟨fl, lctx, nh, gs, th, cr⟩
      $$ Hk Hl1 Hcr
    with ⟨#Hcf, %N, %n, %hN, HM, ⟨%w, Hwr, Hlife⟩, #Hai, #Hids, ⟨%da, %ph, Hbody⟩, #HH, Hsk, Hst⟩
  -- the cluster
  ihave #Hcl : isCluster (memberClD c d boot).γ.cl srvClusterN $$ []
  · iunfold memberCrash.memberClusterFacts at Hcf
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨#Hsrl, -⟩
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  ihave %hsl : ⌜(memberClD c d boot).γ.snapLoc (memberIdD d i) = some N.c.γd⌝ $$ []
  · iunfold compIdsK at Hids
    icases Hids with ⟨%hsl, -⟩
    ipureintro; exact hsl
  icases (lc_split (n := 1) (m := 3)).1 $$ Hl4 with ⟨Hl1, Hl3⟩
  by_cases hpb : (∃ md, w.fresh? = some (.pending md)) ∨ w.born
  · ------------------------------------------------------------------------------------------------------------------
    -- a pending or born WAL: the generation's mark, and the slot at its born form (`compSrvBorn.law`)
    icases compWalLife_mark N.γwf n.γbn n.γpn n.g.γwt w hpb $$ Hlife with ⟨%Q, %hQ, HQ, Hlife⟩
    imod (fupd_mask_subseteq (PROP := IProp etcdDistGF) (E1 := ⊤) (E2 := ⊤ \ ↑memberRobustN)
      CoPset.subseteq_top) with Hclose
    imod (hSB ⟨fl, lctx, nh, gs, th, cr⟩ N n Q hQ) $$ HQ Hsk Hst Hcr with ⟨HQ, Harm⟩
    ihave Hlife := Hlife $$ HQ
    imod Hclose with -
    icases compCrash_life (memberClD c d boot) (memberIdD d i) N P n.g n.γrl n.γbn n.γpn n.g.γwt n.γnm n.γhw n.γds w
        $$ [HM Hlife]
      with (⟨%k, %b, %s, ⟨%hk, %hph⟩, Hrm, Hti, Hf1, Hf2, Hdf, Hpc, Hun, Hunb⟩ | ⟨%md, %hb, #Hsv, #Hborn, HKs⟩)
    · isplitl [HM]
      · iexact HM
      · iexact Hlife
    · -- not born (a pending birth, the first `Save` written): (finding 9 (a)) arm (i) at its not-born form with the
      -- receipt's half is `compCrashLent.law`'s; its born form, arm (ii), and an unlent member invariant are refuted
      icases compX_unborn_split (memberClD c d boot) (memberIdD d i) N.c n.g n.γrl $$ Hun with ⟨Hrs, Hm⟩
      icases Harm with (⟨%γn, %νk, %h, ⟨%hγ, %hγs, %hwa⟩, %ha, -, Hdk, Hwk, Hbr⟩ | ⟨%S, %x, HrS, Htk, -, Hrl⟩)
      · icases Hbr with (#Hbg | ⟨#Hhs, Hrh⟩)
        · -- born form: the birth mark against the store's not-born mark
          iunfold compUnbornK at Hunb
          icases Hunb with ⟨Hu, -⟩
          iexfalso
          iapply Perennial.EtcdGrove.Robust.walBornG_unbornH n.γbn
          iframe Hbg Hu
        icases Hrs with (Hrs | Hlh)
        · -- unlent: raft's durability keep's `raftState` against the member invariant's (until M5)
          imod srvDurKeep_unborn γn (memberIdD d i) νk h RaftState.init $$ Hdk [] Hl1 [Hrs] with %hF
          · rw [hγ]; iexact Hcl
          · rw [hγ]; iexact Hrs
          exact hF.elim
        · -- lent: `compCrashLent.law` (finding 9 (a))
          ihave Hun := compX_unborn_lent (memberClD c d boot) (memberIdD d i) N.c n.g n.γrl $$ [Hlh Hm]
          · iframe Hlh Hm
          iapply (hCL ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' N n γn νk h w k b s da ph hN hsl
              hk hph hγ hwa ha hγs hWA hRB hR)
            $$ Hcf Hcr Hos Hrest Hic [Hl1 Hl3] Hwr Hai Hf1 Hf2 Hdf Hun Hrh Hrm Hti Hpc Hunb Hids Hbody HH Hhs Hdk Hwk
          iapply (lc_split (n := 1) (m := 3)).2
          isplitl [Hl1]
          · iexact Hl1
          · iexact Hl3
      · -- arm (ii): its `raftState` against the member invariant's, or its whole receipt against the lent half
        icases Hrs with (Hrs | Hlh)
        · imod raftState_excl (memberClD c d boot).γ.cl srvClusterN (memberIdD d i) S RaftState.init ⊤ (by simp)
            $$ Hcl HrS Hrs with %hF
          exact hF.elim
        · iexfalso
          iapply compX_receipt_lent n.γrl
          iframe Hrl Hlh
    -- born: the body past the move, so the data crash borrows nothing
    icases dataBodyAt_bornPh (GF := etcdDistGF) N.c (P.cl.atK N.γkb (P.cl.keyOf (memberClD c d boot).γ n.ρo n.γq n.γpf n.γph)) n.g da ph $$ Hborn Hbody with ⟨%hph, Hbody⟩
    ihave Hdu : Perennial.EtcdGrove.Robust.dataUnbornIn (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) N.c n.g ph $$ []
    · obtain ⟨h1, h2, h3⟩ := hph
      cases ph with
      | first => exact absurd rfl h1
      | opened => exact absurd rfl h2
      | moved => exact absurd rfl h3
      | run o => simp only [Perennial.EtcdGrove.Robust.dataUnbornIn]; iempintro
      | ropen o n => simp only [Perennial.EtcdGrove.Robust.dataUnbornIn]; iempintro
      | ren j => simp only [Perennial.EtcdGrove.Robust.dataUnbornIn]; iempintro
      | live j dur m => simp only [Perennial.EtcdGrove.Robust.dataUnbornIn]; iempintro
    icases Harm with (⟨%γn, %νk, %h, ⟨%hγ, %hγs, %hwa⟩, %ha, Hhs, Hdk, Hwk, -⟩ | ⟨%S, %x, HrS, Htk, Hw2, -⟩)
    · -- (B-i) raft's durability keep: `compCrash_born`
      imod compCrash_born (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P ⟨fl, lctx, nh, gs, th, cr⟩
          ⟨fl', lctx, nh', gs', th', cr'⟩ (hR _) (hKB _) (hWA _ _) srvClusterN_rnDurKN etcdCQ (fun _ _ h => h.2)
          (fun _ _ h => h.1) V' hfs hrb walSrvMr_encState_lt N n γn νk h w md da ph
          ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1⟩ hsl hγ hγs ha hb
          $$ Hcf Hcr Hos Hrest Hic [Hl1 Hl3] Hwr Hsv Hborn HKs Hai Hbody HH Hdu Hhs Hdk Hwk
        with ⟨%γm', %ws, Hd, Hp⟩
      · iapply (lc_split (n := 1) (m := 3)).2
        isplitl [Hl1]
        · iexact Hl1
        · iexact Hl3
      imodintro
      iexists γm', MemberDur.image ws
      simp only [compDisk, compProto]
      isplitl [Hd]
      · iexact Hd
      · iexact Hp
    · -- (B-ii, F12 T6 (c), #84 7579284874) raft's state before `newRaftNode` with a born WAL: the slot's arm (ii) (the
      -- WAL opened at the store's handle with its history, or not opened), with the WAL's crash image at its history:
      -- `compCrashPreRaft.law` (a named law, M5's/H7's discharge; its born-in-this-run case is (2a), SCAFFOLD.md)
      iapply (hPR ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' N n w md da ph S x
          ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1⟩ hsl hb hWA hRB hKP hBF)
        $$ Hcf Hcr Hos Hrest Hic [Hl1 Hl3] Hwr Hsv Hborn HKs Hai Hbody HH HrS Htk Hw2
      iapply (lc_split (n := 1) (m := 3)).2
      isplitl [Hl1]
      · iexact Hl1
      · iexact Hl3
  · ------------------------------------------------------------------------------------------------------------------
    -- neither pending nor born: the slot at its general form (`compSrvCrash.law`), the member not born
    imod (fupd_mask_subseteq (PROP := IProp etcdDistGF) (E1 := ⊤) (E2 := ⊤ \ ↑memberRobustN)
      CoPset.subseteq_top) with Hclose
    imod (hS ⟨fl, lctx, nh, gs, th, cr⟩ N n) $$ Hsk Hst Hcr with Harm
    imod Hclose with -
    icases compCrash_life (memberClD c d boot) (memberIdD d i) N P n.g n.γrl n.γbn n.γpn n.g.γwt n.γnm n.γhw n.γds w
        $$ [HM Hlife]
      with (⟨%k, %b, %s, ⟨%hk, %hph⟩, Hrs, Hti, Hf1, Hf2, Hdf, Hpc, Hun, Hunb⟩ | ⟨%md, %hb, -, -⟩)
    · isplitl [HM]
      · iexact HM
      · iexact Hlife
    rotate_right
    · exact absurd (Or.inr hb) hpb
    have hnp : ∀ md, k ≠ .pending md := by
      rintro md rfl
      exact hpb (Or.inl ⟨md, hk⟩)
    icases Harm with (⟨%γn, %νk, %h, ⟨%hγ, %hγs, %hwa⟩, %ha, -, Hdk, Hwk, Hbr⟩ | ⟨%S, %x, HrS, Htk, -, Hrl⟩ |
      ⟨%x, Htk, Hhp, -, Hsl, Hrl⟩ | ⟨%x, %hc, Htk, Hcrt, Hsl, Hrl⟩)
    · -- (i) at a member not born: its born form refuted by the store's not-born mark; its not-born form (finding 9
      -- (a)) refuted at an unlent member invariant (raft's durability keep's `raftState` against the invariant's; the
      -- state stays until M5), and at a lent one `compCrashLent.law`
      icases Hbr with (#Hbg | ⟨#Hhs, Hrh⟩)
      · iunfold compUnbornK at Hunb
        icases Hunb with ⟨Hu, -⟩
        iexfalso
        iapply Perennial.EtcdGrove.Robust.walBornG_unbornH n.γbn
        iframe Hbg Hu
      icases compX_unborn_split (memberClD c d boot) (memberIdD d i) N.c n.g n.γrl $$ Hun with ⟨(Hr0 | Hlh), Hm⟩
      · imod srvDurKeep_unborn γn (memberIdD d i) νk h RaftState.init $$ Hdk [] Hl1 [Hr0] with %hF
        · rw [hγ]; iexact Hcl
        · rw [hγ]; iexact Hr0
        exact hF.elim
      ihave Hun := compX_unborn_lent (memberClD c d boot) (memberIdD d i) N.c n.g n.γrl $$ [Hlh Hm]
      · iframe Hlh Hm
      iapply (hCL ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' N n γn νk h w k b s da ph hN hsl
          hk hph hγ hwa ha hγs hWA hRB hR)
        $$ Hcf Hcr Hos Hrest Hic [Hl1 Hl3] Hwr Hai Hf1 Hf2 Hdf Hun Hrh Hrs Hti Hpc Hunb Hids Hbody HH Hhs Hdk Hwk
      iapply (lc_split (n := 1) (m := 3)).2
      isplitl [Hl1]
      · iexact Hl1
      · iexact Hl3
    · -- (ii) refuted: its `raftState` against the not-born arm's, or (finding 9 (a)) its whole receipt against the
      -- lent half
      icases compX_unborn_split (memberClD c d boot) (memberIdD d i) N.c n.g n.γrl $$ Hun with ⟨(Hr0 | Hlh), -⟩
      · imod raftState_excl (memberClD c d boot).γ.cl srvClusterN (memberIdD d i) S RaftState.init ⊤ (by simp)
          $$ Hcl HrS Hr0 with %hF
        exact hF.elim
      · iexfalso
        iapply compX_receipt_lent n.γrl
        iframe Hrl Hlh
    rotate_right
    · -- (iii′, S0 R9) the WAL created, raft not started: `compCrashCreated_holds`, at the not-born mark whole (the
      -- store's half and the arm's)
      iunfold compUnbornK at Hunb
      icases Hunb with ⟨Hunb, -⟩
      ihave Hunb := Perennial.EtcdGrove.Robust.walUnbornH_join n.γbn $$ [Hunb Hsl]
      · iframe Hunb Hsl
      imod (compCrashCreated_holds (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P ⟨fl, lctx, nh, gs, th, cr⟩
          ⟨fl', lctx, nh', gs', th', cr'⟩ V' N n hc w k b s da ph x hN hk hnp hph hWA hRB)
          $$ Hcf Hcr Hos Hrest Hic Hl3 Hwr Hai Hf1 Hf2 Hdf Hun Hrs Hti Hunb Hids Hbody HH Htk Hcrt Hrl
        with ⟨%γm', Hd, Hp⟩
      imodintro
      iexists γm', MemberDur.fresh
      simp only [compDisk, compProto]
      isplitl [Hd]
      · iexact Hd
      · iexact Hp
    -- (iii) raft never started, the WAL not opened: the store's arms
    iunfold walRepR at Hwr
    icases Hwr with (⟨%iw, %Hs, %dr, %ic, -, Hcw, -⟩ | ⟨%h, Hcur, %ha, -⟩ | ⟨Hfk, -⟩)
    · -- closed: a fresh `w` has no closed arm
      iexfalso
      iapply Perennial.EtcdGrove.etcd_dist.Robust.walClosedK_unborn n.a iw Hs dr ic w k hk $$ Hcw
    · -- open: the handle's one-shot shot, against arm (iii)'s unshot half (gap (a))
      iexfalso
      iapply Perennial.EtcdGrove.Robust.walHdlCur_Q n.γhw n.γhw2 h
      isplitl [Hhp]
      · iexact Hhp
      · iexact Hcur
    -- fresh (U-F): `compCrash_unbornF`, at the not-born mark whole (the store's half and arm (iii)'s, S0 finding 12)
    iunfold compUnbornK at Hunb
    icases Hunb with ⟨Hunb, -⟩
    ihave Hunb := Perennial.EtcdGrove.Robust.walUnbornH_join n.γbn $$ [Hunb Hsl]
    · iframe Hunb Hsl
    let h : WalH etcdDistGF :=
      { toWalA := n.a, inj := inferInstance, w := default, γ := ⟨default, default, 0⟩, md := [], γh := default }
    -- (gap 4(b), point 5 / F12 (E)) `phaseOk C .none b` at an unsaved WAL the crash may drop to `.none`: the member
    -- invariant's unsaved WAL's tie (F12 T6, F2, #84 7579284874), `Hrs`/`Hti`, passed to `compCrash_unbornF`.
    imod compCrash_unbornF (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P ⟨fl, lctx, nh, gs, th, cr⟩
        ⟨fl', lctx, nh', gs', th', cr'⟩ (hWA _ _) hRB V' N n h rfl w k b s da ph x hN hk hnp hph
        $$ Hcf Hcr Hos Hrest Hic Hl3 Hfk Hai Hf1 Hf2 Hdf Hun Hrl Hrs Hti Hunb Hids Hbody HH Htk
      with ⟨%γm', Hd, Hp⟩
    imodintro
    iexists γm', MemberDur.fresh
    simp only [compDisk, compProto]
    isplitl [Hd]
    · iexact Hd
    · iexact Hp

/-- **(5) restCrash's `.image ws` arm** (H7-restcrash): the disk at rest at an image crosses the crash at the same image,
credit-free (the law's credit strips the later before): the WAL area and the data directory by `compRestCrash_rowsI`
(the WAL's closed files by the area's crash, the data directory raw), the image's data rows by `compRestD_crash` at a
fresh registry `γm'` (the protocol state's registry), the WAL's crash image as is; the area at the next generation by
`compWalA_crash.law`. -/
theorem I_comp_restCrash_image (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (hWA : compWalA_crash.law P) (hRB : receiptBound etcdDistGF ≤ 2 ^ 62)
    (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (hL : L.goose_go_local_context = lctx)
    (hL' : L'.goose_go_local_context = lctx) (γm : GName) (ws : DiskImage) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ compDiskI C cfg id P γm (atCtx L) ws -∗ slotProtoI (hG := ⟨G, atCtx L⟩) C id γm ws.S -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), compDisk C cfg id P γm' L' ds' ∗
        compProto (hG := ⟨G, atCtx L'⟩) C id γm' ds') := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst lc lc'
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨hRB⟩
  have hfs : ∃ cx, backend.theFs etcdDistGF = some cx := ⟨_, backend.theFs_eq etcdDistGF (ne := etcdFsNoErr)⟩
  iintro Hdisk Hpr #Hcr Hrest Hic #Hos
  iunfold compDiskI at Hdisk
  icases Hdisk with ⟨%N, %a, %w, %d, %md, %hp, Hw, Ht, #Hai, Hidle, Hcar, Hsv, Hborn, HKs, Hri⟩
  obtain ⟨hdd, hwa, hR, hgeo, habs, hsl⟩ := hp
  obtain ⟨hne, hr, hia, hcl, hfit, hpa0⟩ := hgeo
  have hext : a.ext = etcdFsSemStall := a.has.sem_eq.symm.trans etcdNetExts_hasFs.sem_eq
  have hsd : config.snapDirOf N.c.dd = joinPath N.c.dd [go!"member", go!"snap"] := by
    rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
    simp [Fs.child, joinPath, List.append_assoc]
  rcases w with _ | ⟨md', _ | ⟨c0, H⟩, m⟩
  · simp [Perennial.EtcdGrove.Robust.absOf] at habs
  · simp [Perennial.EtcdGrove.Robust.absOf] at habs
  imod compRestCrash_rowsI ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ a hext etcdCQ
      (fun _ _ h => h.2) (fun _ _ h => h.1) V' N.c (P.cl.at N.γkb) d hR hne hr hia hsd
      hfit hfs hrb walSrvMr_encState_lt md' c0 H m _ $$ Hai Hcr Hw Ht Hos Hrest Hidle Hcar
    with ⟨%W', %D2, %hW, Hrep, Ht', Hai', Hidle', Hcar', -⟩
  icases (compRestI_split (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) C id γm ws.σ ws.D ws.S).1 $$ Hri
    with ⟨Hd, Hci⟩
  imod compRestD_crash C id ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ γm ws.D $$ Hd Hic
    with ⟨%γm', Hd', Hreg⟩
  have hbn : Perennial.EtcdGrove.Robust.dataBorn (hG := ⟨G, atCtx (atCtx ⟨fl, lctx, nh, gs, th, cr⟩)⟩) N.c.γf ⊢
      Perennial.EtcdGrove.Robust.dataBorn (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) N.c.γf := .rfl
  ihave Hborn := hbn $$ Hborn
  have hci : wal.crashImageR (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) C.γ.cl ws.S ws.σ ⊢
      wal.crashImageR (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) C.γ.cl ws.S ws.σ := .rfl
  ihave Hci := hci $$ Hci
  iunfold slotProtoI at Hpr
  icases Hpr with ⟨Hrs, Hv, -⟩
  imodintro
  iexists γm', MemberDur.image ws
  simp only [compDisk, compProto]
  isplitl [Hrep Ht' Hai' Hidle' Hcar' Hsv Hborn HKs Hd' Hci]
  · iunfold compDiskI
    iexists N, { a with W := W' }, WalAbs.made md' (c0 :: H) m, d, md
    isplitr
    · ipureintro
      exact ⟨hdd, hWA _ _ a W' hwa hW, hR, ⟨hne, hr, hia, hcl, hfit, hpa0⟩, habs, hsl⟩
    -- (#92 n4b) the dangling row names no generation
    isplitl [Hrep]
    · ihave Hrep := Perennial.EtcdGrove.Robust.walRepCD_mono (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) _
        (walDanglingValid (hG := ⟨G, atCtx (atCtx ⟨fl, lctx, nh, gs, th, cr⟩)⟩) C.γ.cl (C.γ.snapLoc id))
        (walDanglingValid (hG := ⟨G, atCtx (atCtx ⟨fl', lctx, nh', gs', th', cr'⟩)⟩) C.γ.cl (C.γ.snapLoc id))
        (fun _ => .rfl) _ $$ Hrep
      iexact Hrep
    isplitl [Ht']; · iexact Ht'
    isplitl [Hai']; · iexact Hai'
    isplitl [Hidle']; · iexact Hidle'
    isplitl [Hcar']; · iexact Hcar'
    isplitl [Hsv]; · iexact Hsv
    isplitl [Hborn]; · iexact Hborn
    isplitl [HKs]; · iexact HKs
    iapply (compRestI_split (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) C id γm' ws.σ ws.D ws.S).2
    isplitl [Hd']; · iexact Hd'
    iexact Hci
  iunfold slotProtoI
  iframe Hrs Hv Hreg

/-- The first start's non-area rows across a crash: ghost but for the prefix's invariant (heap-level: its generators'
`prefix` fields), which `idPfxInv_crash` moves with the id issuer's crash start. -/
theorem compRestF_crash (L L' : GooseLocalGS etcdDistGF) (C : MemberCl) (id : w64) :
    ⊢ compRestF (hG := ⟨G, atCtx L⟩) C id -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) ={⊤}=∗
      compRestF (hG := ⟨G, atCtx L'⟩) C id := by
  iintro H Hic
  iunfold compRestF at H
  icases H with ⟨%n, %x, %γs, %cok, %rev, %hx, ⟨H1, H2, H3⟩, H4, ⟨H5, H6, H7⟩, H8⟩
  ihave H8' : iprop(|={⊤}=> (idPfxTok (GF := etcdDistGF) C.gen (idPfxOf (W16 (uint.Z id))) ∨
      idPfxInv (hG := ⟨G, atCtx L'⟩) C.gen (idPfxOf (W16 (uint.Z id))))) $$ [H8 Hic]
  · icases H8 with (Ht | #Hpi)
    · imodintro; ileft; iexact Ht
    · imod (idPfxInv_crash (Gg := G) (atCtx L) (atCtx L') (semL := sem) (semL' := sem) C.gen
          (idPfxOf (W16 (uint.Z id)))) $$ Hpi Hic with Hpi'
      imodintro; iright; iexact Hpi'
  imod H8'
  imodintro
  iunfold compRestF
  iexists n, x, γs, cok, rev
  isplitr; · ipureintro; exact hx
  isplitl [H1 H2 H3]
  · isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5 H6 H7]
  · isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    iexact H7
  iexact H8'

/-- The first start's protocol state is ghost. -/
theorem compProtoF_gen (L L' : GooseLocalGS etcdDistGF) (C : MemberCl) (id : w64) (γm : GName) :
    compProtoF (hG := ⟨G, atCtx L⟩) C id γm ⊢ compProtoF (hG := ⟨G, atCtx L'⟩) C id γm := by
  unfold compProtoF; exact .rfl

/-- The data component's carry is ghost. -/
theorem dataCarry_gen (L L' : GooseLocalGS etcdDistGF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl etcdDistGF) (born : Bool) (d : DataAbs) :
    dataCarry L c cl born d ⊢ dataCarry L' c cl born d := by
  unfold dataCarry; exact .rfl

/-- **(5) restCrash's `.fresh` arm** (H7-restcrash, 2026-12-09): a fresh disk at rest crosses the crash.
- **The WAL.** `walRepCF`'s phase gives `memberWal_crashLeftR`'s row (`walRestRow_crash`): absent or unnamed with the
  backend at a `.none` phase, at `blank = false`, to case (A) or (C), `k' = none`; named, at `blank = true`, to case (B),
  `k' = unsaved md'` (`compWalBlank_of_blankA`). The files' arm (a Save written, not synced: torn possible) crosses by
  `memberWal_crashTorn` to the same arm, `k' = unsaved md`, the area's rows in `walAreaTornAK` (area D).
- **The data.** `dataIdleFresh_crash12` (arms 1-2, the data directory's whole call permission kept) and
  `dataIdleFresh_crash3` (`member/snap` present: the permission to the snapshot directory, the durable spine kept,
  compLeftRows' (α) right arm).
- **The rows.** The data directory's path claim and whole call permission come from the new generation's shared mode and
  `memberWal_crashLeftR`'s permissions; the lifecycle half moves `k → k'`; the rest is ghost, carried. -/
theorem I_comp_restCrash_fresh (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (hWA : compWalA_crash.law P) (hRB : receiptBound etcdDistGF ≤ 2 ^ 62)
    (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (hL : L.goose_go_local_context = lctx)
    (hL' : L'.goose_go_local_context = lctx) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ compDiskF C cfg id P (atCtx L) -∗ compProtoF (hG := ⟨G, atCtx L⟩) C id γm -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), compDisk C cfg id P γm' L' ds' ∗
        compProto (hG := ⟨G, atCtx L'⟩) C id γm' ds') := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst lc lc'
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨hRB⟩
  iintro Hdisk Hpr #Hcr Hrest Hic #Hos
  iunfold compDiskF at Hdisk
  icases Hdisk with ⟨%N, %a, %w, %d, %k, %b, %hp, Hw, #Hai, -, -, Hf1, Hf2, Hidle, Hcar, Hdf, Hrf, Hrows⟩
  obtain ⟨hdd, hwa, hR, hgeo, hsl, hrw, habs, hk, hnp, hph, hft⟩ := hp
  obtain ⟨hne, hr, hia, hcl, hfit, hpa0⟩ := hgeo
  have hext : a.ext = etcdFsSemStall := a.has.sem_eq.symm.trans etcdNetExts_hasFs.sem_eq
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  simp only at hext
  subst hext
  obtain rfl : semOk = etcdFsSemOk := Subsingleton.elim _ _
  obtain rfl : has = etcdNetExts_hasFs := Subsingleton.elim _ _
  icases compLeft_split (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) _ rfl N.c.dd $$ Hrows with ⟨Ht, -, Hak⟩
  ihave Hdur : iprop(⌜dir = srvWalDirOf N.c.dd ∧ WalFs.InArea r dir go!"wal" ∧ cleanAbsPath r ∧
      Sio.path dir⌝ ∗ WalFs.dirDurable (W := W) r) $$ [Hak]
  · iunfold compLeftAK at Hak
    icases Hak with (Ha | Ha | Ha | Ha)
    · iunfold walAreaFreshAK at Ha
      icases Ha with ⟨%hpa, ⟨-, #Hd, -, -, -, -⟩⟩
      iframe Hd; ipureintro; exact hpa
    · iunfold walAreaBlankAK at Ha
      icases Ha with ⟨%hpa, ⟨-, #Hd, -, -, -⟩, -⟩
      iframe Hd; ipureintro; exact hpa
    · iunfold walAreaUnnamedAK at Ha
      icases Ha with ⟨%hpa, ⟨-, #Hd, -, -, -⟩, -⟩
      iframe Hd; ipureintro; exact hpa
    · iunfold Perennial.EtcdGrove.Robust.walAreaTornAK at Ha
      icases Ha with ⟨%hpa, ⟨-, #Hd, -, -, -⟩, -⟩
      iframe Hd; ipureintro; exact hpa
  icases Hdur with ⟨%hpa, #Hdur⟩
  -- the WAL area as a handle's (`memberWal_crashLeftR` reads only its area)
  let h : WalH etcdDistGF :=
    { toWalA := ⟨etcdFsSemStall, etcdFsSemOk, etcdNetExts_hasFs, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩,
      inj := inferInstance, w := default, γ := ⟨default, default, 0⟩, md := [], γh := default }
  ihave Hk := Perennial.EtcdGrove.Robust.srvWalKeep_of_area (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) h _ rfl
    $$ [Ht]
  · iframe Hai Ht
  -- the row: `walRepCF`'s phase (or the torn files)
  ihave Hrow : iprop((∃ (blank : Bool) (i : Nat) (o : Option WalDur),
      ⌜(∀ d0, o = some d0 → walNoSaveD d0) ∧ (blank = true → o.isSome = true) ∧
        (blank = false → Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b)⌝ ∗
      -- (hKBnone (C′)) the lineage witness: unshot at an absent or unnamed WAL, `walKBU` at a named one
      ((⌜blank = false⌝ ∗ (P.cl.at N.γkb).KBnone) ∨ (⌜blank = true⌝ ∗ walKBU P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b)) ∗
      (letI := h.ext; letI := h.semOk; letI := h.has
       iprop(WalFs.dirDurable (W := h.W) h.r ∗ WalFs.walDirIsI (W := h.W) h.dir i o ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗
        (⌜blank = false⌝ ∨ (⌜blank = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i)) ∗
        Perennial.EtcdGrove.Robust.walPreOk h.toWalA))) ∨
      (∃ md : Perennial.EtcdGrove.Robust.WalMeta, (∃ (i : Nat) (σ : StorContents) (id cid : w64),
        walFilesK h.toWalA id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝ ∗ Perennial.EtcdGrove.Robust.walPreLone h.toWalA) ∗
        walKBU P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b) ∨
      (⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗ Perennial.EtcdGrove.Robust.walNoneU h.toWalA ∗
        (P.cl.at N.γkb).KBnone)) $$ [Hw]
  · rcases w with _ | ⟨md, _ | ⟨c0, H⟩, m⟩
    · simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
      subst hk
      isimp only [walRepCF] at Hw
      icases Hw with ⟨Hw, HKn, #Hpo⟩
      icases Perennial.EtcdGrove.Robust.walNoneT_split (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) h.toWalA $$ Hw with (Hw | Hw)
      rotate_right
      · -- (#92 tornwin) the unnamed WAL a crash in `Discard`'s window leaves
        iright; iright
        iframe Hw HKn
        ipureintro; exact hph
      isimp only [Perennial.EtcdGrove.Robust.walRepC] at Hw
      icases Hw with ⟨%i, %o, Hd, %ho, Hcl⟩
      ileft
      iexists false, i, o
      isplitr; · ipureintro; exact ⟨ho, by simp, fun _ => hph⟩
      isplitl [HKn]; · ileft; iframe HKn; ipureintro; rfl
      iframe Hdur Hpo
      isplitl [Hd]; · iexact Hd
      isplitl [Hcl]; · iexact Hcl
      ileft; ipureintro; rfl
    · simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
      subst hk
      isimp only [walRepCF] at Hw
      icases Hw with ⟨%hm, #Hpo, (⟨%i, %d0, Hd, #Hcl, %hnd, Hnm⟩ | ⟨%i, %σ, %id, %cid, Htorn, %hmd, HKb, #Hpl⟩)⟩
      rotate_right
      · iright; ileft; iexists md
        iframe HKb
        iexists i, σ, id, cid
        iframe Htorn Hpl
        ipureintro; exact hmd
      ileft
      iunfold WalFs.walDiskAtI at Hd
      icases Hnm with (⟨#Hn, HKb⟩ | ⟨%hph0, HKn⟩)
      · iexists true, i, some d0
        isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, fun _ => rfl, fun h => by cases h⟩
        isplitl [HKb]; · iright; iframe HKb; ipureintro; rfl
        iframe Hdur Hpo
        isplitl [Hd]; · iexact Hd
        isplitr; · iright; iexact Hcl
        iright; isplitr; · ipureintro; rfl
        iexact Hn
      · iexists false, i, some d0
        isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, by simp, fun _ => hph0⟩
        isplitl [HKn]; · ileft; iframe HKn; ipureintro; rfl
        iframe Hdur Hpo
        isplitl [Hd]; · iexact Hd
        isplitr; · iright; iexact Hcl
        ileft; ipureintro; rfl
    · exfalso
      cases m with
      | zero => simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk; exact hnp _ hk.symm
      | succ m => simp [Perennial.EtcdGrove.Robust.WalAbs.fresh?] at hk
  ihave Hwal : iprop(|={⊤}=> ∃ (W' : WalFs.WalGS etcdDistGF) (D' : List Fs.Ino),
      ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
      (∃ (w' : WalAbs) (k' : Perennial.EtcdGrove.Robust.WalFresh),
        ⌜w'.fresh? = some k' ∧ (∀ md, k' ≠ .pending md) ∧ Perennial.EtcdGrove.Robust.phaseOk P.cl.C k' b ∧
          Perennial.EtcdGrove.Robust.absOf RaftState.init w' d = .fresh⌝ ∗
        walRepCF (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b { h.toWalA with W := W' } w' ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) { h.toWalA with W := W' } ∗
        compLeftAK (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) { h.toWalA with W := W' } N.c.dd ∗
        WalFs.walCrashTok (W := W')) ∗
      ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
        Fs.osNames (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
      Fs.osSharedInv (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) h.R ∗ Fs.osAboveInv (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) ∗
      ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
        Fs.osCallPerm (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) r' 1) ∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx ⟨fl, lctx, nh, gs, th, cr⟩)) (Fs.gooseOsGS (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩))
        (D' ++ []) true V') $$ [Hrow Hk Hrest]
  · icases Hrow with (⟨%blank, %i, %o, ⟨%ho, %hbo, %hbf⟩, HKb, Hrw⟩ | ⟨%md, Htorn, HKb⟩ | ⟨%hph0, Hun, HKb⟩)
    · imod memberCrash.memberWal_crashLeftR ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ h blank
        (srvWalDirOf N.c.dd) _ iprop(True) hpa etcdCQ (fun _ _ h => h.2) V' [] (by simp) hr hrb
        walSrvMr_encState_lt ⊤ (by simp) (by simp)
        (fun W' => walRestRow_crash ⟨fl', lctx, nh', gs', th', cr'⟩ h blank i o ho hbo W' ⊤) $$ Hk Hrw Hcr Hos Hrest
      with ⟨%W', %D', Harea, -, HJs, #Hsh', #Hab', Hperms, %hpw, Hrest, -⟩
      imodintro
      iexists W', D'
      isplitr; · ipureintro; exact hpw
      iframe HJs Hsh' Hab' Hperms Hrest
      · icases Harea with (⟨%hb, Ha, #Hpo⟩ | ⟨%hb, Ha⟩ | ⟨%hb, Ha⟩)
        · icases compWalNone_of_freshA (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) _ _ $$ Ha
            with ⟨Hrep, #Hai', Hak', Ht'⟩
          iexists WalAbs.none, Perennial.EtcdGrove.Robust.WalFresh.none
          isplitr; · ipureintro; exact ⟨rfl, ⟨(by intro md h; cases h), ⟨hbf hb, rfl⟩⟩⟩
          isplitl [Hrep HKb]
          · iapply (walRepCF_none (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b _)
            iframe Hrep Hpo
            icases HKb with (⟨-, HKn⟩ | ⟨%hbt, -⟩)
            · iexact HKn
            · exfalso; rw [hb] at hbt; cases hbt
          iframe Hai' Ht'
          iunfold compLeftAK; ileft; iexact Hak'
        · icases compWalBlank_of_blankA P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b ⟨fl', lctx, nh', gs', th', cr'⟩ _ _ $$ [Ha HKb]
            with ⟨%md', Hrep, #Hai', Hak', Ht'⟩
          · iframe Ha
            icases HKb with (⟨%hbf', -⟩ | ⟨-, HKb⟩)
            · exfalso; rw [hb] at hbf'; cases hbf'
            · iexact HKb
          iexists WalAbs.made md' [] 0, Perennial.EtcdGrove.Robust.WalFresh.unsaved md'
          isplitr; · ipureintro; exact ⟨rfl, ⟨(by intro md h; cases h), ⟨trivial, rfl⟩⟩⟩
          iframe Hrep Hai' Ht'
          iunfold compLeftAK; iright; ileft; iexact Hak'
        · icases compWalNone_of_unnamedA ⟨fl', lctx, nh', gs', th', cr'⟩ _ _ $$ Ha
            with ⟨Hrep, #Hai', Hak', Ht', #Hpo⟩
          iexists WalAbs.none, Perennial.EtcdGrove.Robust.WalFresh.none
          isplitr; · ipureintro; exact ⟨rfl, ⟨(by intro md h; cases h), ⟨hbf hb, rfl⟩⟩⟩
          isplitl [Hrep HKb]
          · iapply (walRepCF_none (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b _)
            iframe Hrep Hpo
            icases HKb with (⟨-, HKn⟩ | ⟨%hbt, -⟩)
            · iexact HKn
            · exfalso; rw [hb] at hbt; cases hbt
          iframe Hai' Ht'
          iunfold compLeftAK; iright; iright; ileft; iexact Hak'
    · imod memberWal_crashTorn ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ h (srvWalDirOf N.c.dd) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b md hpa etcdCQ (fun _ _ h => h.2)
          V' [] (by simp) hr hrb walSrvMr_encState_lt ⊤ (by simp) (by simp) $$ Hk Hdur Htorn HKb Hcr Hos Hrest
        with ⟨%W', %D', Hrep, #Hai', Hak', Ht', -, HJs, #Hsh', #Hab', Hperms, %hpw, Hrest⟩
      imodintro
      iexists W', D'
      isplitr; · ipureintro; exact hpw
      iframe HJs Hsh' Hab' Hperms Hrest
      iexists WalAbs.made md [] 0, Perennial.EtcdGrove.Robust.WalFresh.unsaved md
      isplitr; · ipureintro; exact ⟨rfl, ⟨(by intro md h; cases h), ⟨trivial, rfl⟩⟩⟩
      iframe Hrep Hai' Ht'
      iunfold compLeftAK; iright; iright; iright; iexact Hak'
    · -- (#92 tornwin) the unnamed WAL at `.none`: `memberWal_crashUnnT`, to `.none` again
      imod memberWal_crashUnnT ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ h (srvWalDirOf N.c.dd) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b
          hpa etcdCQ (fun _ _ h => h.2) V' [] (by simp) hr hrb walSrvMr_encState_lt ⊤ (by simp) (by simp)
          $$ Hk Hdur Hun HKb Hcr Hos Hrest
        with ⟨%W', %D', Hrep, #Hai', Hak', Ht', -, HJs, #Hsh', #Hab', Hperms, %hpw, Hrest⟩
      imodintro
      iexists W', D'
      isplitr; · ipureintro; exact hpw
      iframe HJs Hsh' Hab' Hperms Hrest
      iexists WalAbs.none, Perennial.EtcdGrove.Robust.WalFresh.none
      isplitr; · ipureintro; exact ⟨rfl, ⟨(by intro md h; cases h), ⟨hph0, rfl⟩⟩⟩
      iframe Hrep Hai' Ht'
      iunfold compLeftAK; iright; iright; iright; iexact Hak'
  imod Hwal with ⟨%W', %D', %hpw, Hw', HJs, #Hsh', #Hab', Hperms, Hrest⟩
  obtain ⟨hWR, hwf, hV2, hD'⟩ := hpw
  imod Fs.osSharedInv_rootsOk (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) R (E := ⊤) (by simp) $$ Hsh' with %hRok
  icases Hw' with ⟨%w', %k', ⟨%hk', %hnp', %hph', %habs'⟩, Hrep', #Hai', Hak', Ht'⟩
  -- the data directory at the new generation
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hidle
  icases Perennial.EtcdGrove.Robust.dataIdleFresh_root _ _ _ _ $$ Hidle with ⟨%hjd, Hidle⟩
  obtain ⟨jd, hrd⟩ := hjd
  rw [hR] at hrd
  have hjne : jd ≠ jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hrd hr rfl))
  have hJs : ∀ jd', (N.c.dd, jd') ∈ N.c.R → jd' ∈ WalFs.bootRest V'.now jr ∧
      ∀ jm, V'.now.entry jd' go!"member" = some (.dir jm) → jm ∈ WalFs.bootRest V'.now jr := by
    intro jd' hd'
    rw [hR] at hd'
    have hne' : jd' ≠ jr := by
      intro e; subst e
      exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd' hr rfl))
    exact ⟨mem_bootRest_desc hwf hr hd' hne' .refl,
      fun jm hem => mem_bootRest_desc hwf hr hd' hne' (.step jd' _ jm .refl hem)⟩
  have hDd : ∀ jd', (N.c.dd, jd') ∈ N.c.R → ∀ i ∈ D' ++ [], ∀ j b, WalFs.TDesc V'.now jd' j →
      V'.now.entry j b ≠ some (.file i) := by
    intro jd' hd' i hi j b htd he
    rw [hR] at hd'
    have hne' : jd' ≠ jr := by
      intro e; subst e
      exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd' hr rfl))
    exact not_inAreaDir_desc hwf hr hd' hne' htd he (hD' i (by simpa using hi))
  iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
  icases Hai with ⟨-, #HshL, -⟩
  ihave #HshL2 : iprop(Fs.osSharedInv (L := atCtx ⟨fl, lctx, nh, gs, th, cr⟩) N.c.R) $$ []
  · rw [hR]; iexact HshL
  -- the data directory's rows at the new generation
  imod Fs.osPathS_root (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) R N.c.dd jd (DFrac.own 1) hrd (by simp) $$ Hsh'
    with Hpath
  icases permRest_take (atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) R r N.c.dd jd hRok hrd hne $$ Hperms with ⟨Hcp, -⟩
  ihave #HshN : iprop(Fs.osSharedInv (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) N.c.R) $$ []
  · rw [hR]; iexact Hsh'
  have hsd : config.snapDirOf N.c.dd = joinPath N.c.dd [go!"member", go!"snap"] := by
    rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
    simp [Fs.child, joinPath, List.append_assoc]
  have hfs : ∃ cx, backend.theFs etcdDistGF = some cx := ⟨_, backend.theFs_eq etcdDistGF (ne := etcdFsNoErr)⟩
  -- the data directory: arms 1-2 keep the whole call permission, arm 3 (the spine durable) gives it to the
  -- snapshot directory and keeps the spine (compLeftRows' (α))
  ihave Hdata : iprop(|={⊤}=> ∃ D2 : List Fs.Ino,
      Perennial.EtcdGrove.Robust.dataIdleFresh ⟨fl', lctx, nh', gs', th', cr'⟩ N.c (P.cl.at N.γkb) d.db ∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx ⟨fl, lctx, nh, gs, th, cr⟩)) (Fs.gooseOsGS (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩))
        (D2 ++ (D' ++ [])) true V' ∗
      (Fs.osCallPerm (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) (Fs.callKey R N.c.dd) 1 ∨
        ∃ js : Fs.Ino, osSpineDur (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) jd [go!"member", go!"snap"] js))
      $$ [Hrest HJs Hidle Hcp]
  · imod Perennial.EtcdGrove.Robust.dataIdleFresh_crash12 etcdCQ ⟨fl, lctx, nh, gs, th, cr⟩
        ⟨fl', lctx, nh', gs', th', cr'⟩ (D' ++ []) true V' (WalFs.bootRest V'.now jr) N.c (P.cl.at N.γkb) d.db hV2
        (by rw [hR]; exact hwf) hJs hDd $$ Hrest HshL2 HJs Hidle
      with (⟨%D2, Hidle', Hrest⟩ | ⟨Hrest, HJs, %jd2, %js, %hs, %blank, ⟨%hrd2, %hss, %hVl⟩, #Hsp, Hdbn, Hdbi, Hna⟩)
    · imodintro
      iexists D2
      iframe Hidle' Hrest
      ileft; iexact Hcp
    have hrd2' := hrd2
    rw [hR] at hrd2'
    have ejd : jd = jd2 := (congrArg Prod.snd (FromMathlib.inj_on_of_nodup_map hRok.1 hrd2' hrd rfl)).symm
    subst ejd
    have hkey : Fs.callKey N.c.R (config.snapDirOf N.c.dd) = Fs.callKey R N.c.dd := by
      rw [hsd, hR]; exact Fs.callKey_joinPath hRok hrd _
    ihave Hown : Perennial.EtcdGrove.Robust.dataSnapOwnJ ⟨fl', lctx, nh', gs', th', cr'⟩ N.c $$ [Hcp]
    · iunfold Perennial.EtcdGrove.Robust.dataSnapOwnJ
      iframe Hos
      rw [hkey]; iexact Hcp
    have hJs3 : ∀ jm J, V'.now.entry jd go!"member" = some (.dir jm) → V'.now.entry jm go!"snap" = some (.dir J) →
        jd ∈ WalFs.bootRest V'.now jr ∧ jm ∈ WalFs.bootRest V'.now jr ∧ J ∈ WalFs.bootRest V'.now jr :=
      fun jm J h1 h2 => crashK.spine_bootRest hwf hr hrd hjne h1 h2
    imod Perennial.EtcdGrove.Robust.dataIdleFresh_crash3 etcdCQ ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ (D' ++ []) true V'
        (WalFs.bootRest V'.now jr) N.c (P.cl.at N.γkb) d.db jd js hs blank hrd2 hss hfs hV2 (by rw [hR]; exact hwf) hJs3 hsd hfit
        (hDd jd hrd2) hVl $$ Hrest HshL2 HshN HJs Hown Hsp Hdbn Hdbi Hna
      with ⟨%D3, Hidle', #Hsp', Hrest⟩
    imodintro
    iexists D3
    iframe Hidle' Hrest
    iright; iexists js; iexact Hsp'
  imod Hdata with ⟨%D2, Hidle', Hrest, Hperm⟩
  -- the lifecycle half to `k'`
  iunfold Perennial.EtcdGrove.Robust.walFresh at Hf1 Hf2
  imod dghostVar_update_halves (Perennial.EtcdGrove.Robust.WalPhase.fresh k') N.γwf _ _ $$ Hf1 Hf2 with ⟨Hf1, Hf2⟩
  -- the ghost rows across generations
  ihave Hcar := dataCarry_gen ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ N.c (P.cl.at N.γkb) false d $$ Hcar
  have hdf : dataFresh (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) N.c.γf (1 : Qp).half b ⊢
      dataFresh (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) N.c.γf (1 : Qp).half b := .rfl
  ihave Hdf := hdf $$ Hdf
  imod compRestF_crash ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ C id $$ Hrf Hic with Hrf
  ihave Hpr := compProtoF_gen ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ C id γm $$ Hpr
  imodintro
  iexists γm, MemberDur.fresh
  simp only [compDisk, compProto]
  isplitr [Hpr]
  · iunfold compDiskF
    iexists N, { h.toWalA with W := W' }, w', d, k', b
    isplitr
    · ipureintro
      exact ⟨hdd, hWA _ _ _ W' hwa hWR, hR, ⟨hne, hr, hia, hcl, hfit, hpa0⟩, hsl, hrw, habs', hk', hnp', hph', hft⟩
    isplitl [Hrep']; · iexact Hrep'
    isplitr; · iexact Hai'
    isplitr; · iexact Hos
    isplitr; · iexact Hab'
    isplitl [Hf1]; · iunfold Perennial.EtcdGrove.Robust.walFresh; iexact Hf1
    isplitl [Hf2]; · iunfold Perennial.EtcdGrove.Robust.walFresh; iexact Hf2
    isplitl [Hidle']
    · iunfold dataIdle
      isplitr; · ipureintro; exact hpend
      isimp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hidle'
    isplitl [Hcar]; · iexact Hcar
    isplitl [Hdf]; · iexact Hdf
    isplitl [Hrf]; · iexact Hrf
    iright
    iunfold compLeftRows
    iunfold compLeftAK at Hak'
    isplitl [Ht']; · iexact Ht'
    isplitl [Hak']; · iexact Hak'
    iexists jd
    iframe Hpath
    iexact Hperm
  iexact Hpr

/-- **(5) restCrash** (H7-restcrash): the law's one credit strips the later (`lc_fupd_elim_later`); then, by the
abstract state's case, the `.image ws` arm is `I_comp_restCrash_image` (proved, credit-free, over `compWalA_crash.law`
and the receipt bound, as `I_comp_crash`); the `.fresh` arm is `I_comp_restCrash_fresh` (through `memberWal_crashLeftR`
or, torn, `memberWal_crashTorn`, to `compLeftRows`; the data by `dataIdleFresh_crash12`/`_crash3`). It keeps the disk's `compGeo` (the area at new names
`{a with W := W'}`, the data names unchanged). -/
theorem I_comp_restCrash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hWA : compWalA_crash.law P) (hRB : receiptBound etcdDistGF ≤ 2 ^ 62) :
    MemberDiskI.restCrash.law (I_compD c d boot i P) (memberClD c d boot) etcdCQ := by
  intro L L' V' hL hL'
  iintro #Hcf Hg Hlc #Hcr Hrest Hic Hos
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hg with Hg
  icases Hg with ⟨%γm, %ds, Hd, Hp⟩
  cases ds with
  | fresh =>
    have h1 : (I_compD c d boot i P).disk γm (atCtx L) .fresh ⊢
        compDiskF (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P (atCtx L) := .rfl
    have h2 : (I_compD c d boot i P).proto γm (atCtx L) .fresh ⊢
        compProtoF (hG := ⟨G, atCtx L⟩) (memberClD c d boot) (memberIdD d i) γm := .rfl
    ihave Hd := h1 $$ Hd
    ihave Hp := h2 $$ Hp
    iapply (I_comp_restCrash_fresh (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P hWA hRB L L' V' hL hL'
      γm) $$ Hd Hp Hcr Hrest Hic Hos
  | image ws =>
    have h1 : (I_compD c d boot i P).disk γm (atCtx L) (.image ws) ⊢
        compDiskI (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm (atCtx L) ws := .rfl
    have h2 : (I_compD c d boot i P).proto γm (atCtx L) (.image ws) ⊢
        slotProtoI (hG := ⟨G, atCtx L⟩) (memberClD c d boot) (memberIdD d i) γm ws.S := .rfl
    ihave Hd := h1 $$ Hd
    ihave Hp := h2 $$ Hp
    iapply (I_comp_restCrash_image (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P hWA hRB L L' V' hL hL'
      γm ws) $$ Hd Hp Hcr Hrest Hic Hos

/-- (4) newServer's `.fresh` arm: `RestartComp.lean`'s `newServerF.law` (`NewServer`'s first-start arm at the component
custody; discharged at `compPK` by `newServerF_of_specCaseComp`). -/
theorem I_comp_newServer_fresh (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (hNSF : newServerF.law c d boot i P) (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (I_compD c d boot i P).code γm L .fresh -∗
      server.MainLogger.nsStepC true (fun _ => True) (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) :=
  hNSF L γm cv lg hL hT

/-- (4) newServer's `.image w` arm: `RestartComp.lean`'s `I_comp_newServer_image_X` at `compRP`, over
`newServerR.law` (`NewServer`'s crashed arm at the component custody). -/
theorem I_comp_newServer_image (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (hNS : newServerR.law (compRP Wc Dc) c d boot i P) (w : DiskImage)
    (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (I_compD c d boot i P).code γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) :=
  I_comp_newServer_image_X (compRP Wc Dc) c d boot i P hNS w L γm cv lg hL hT

/-- **(4) newServer**, by the abstract state's case (the two arms above). -/
theorem I_comp_newServer (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hNS : newServerR.law (compRP Wc Dc) c d boot i P) (hNSF : newServerF.law c d boot i P) :
    MemberDiskI.newServer.law (I_compD c d boot i P) c d boot i (fun _ => True) := by
  intro L γm ds cv lg hL hT
  cases ds with
  | fresh => exact I_comp_newServer_fresh c d boot i P hNSF L γm cv lg hL hT
  | image w => exact I_comp_newServer_image Wc Dc c d boot i P hNS w L γm cv lg hL hT

/-- **`I_comp`'s laws** (from the lemmas above: the `sorry`'d ones, and the `.image` arms over `RestartComp.lean`'s
named restart laws at `compRP Wc Dc`). -/
theorem I_comp_laws (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hW : walBootR.law (compRP Wc Dc)) (hD : dataBootR.law (compRP Wc Dc) P)
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P)
    (hNS : newServerR.law (compRP Wc Dc) c d boot i P) (hNSF : newServerF.law c d boot i P)
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i) P)
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i) P)
    (hR : ∀ L : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i) P)
    (hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P)
    (hWA : compWalA_crash.law P)
    (hok : MemberDiskI.StartOk c d boot) (Hd : d.WellFormed) (Hauth : d.cfg.auth = false)
    (Hrb : receiptBound etcdDistGF ≤ etcdSteps) (hWAF : compWalA_first.law (memberCfgD d i) P)
    (hm : compBootMarshal.law (memberClD c d boot))
    (hMF : memBootFK.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P) (hPC : compPreCreate.law P)
    (hnn : mvcc.api.names_nonempty.law)
    (hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i) P)
    (hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF))
    (hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P)
    -- (#92 P10 swap T5) `Start` at every start mode (the component's laws build at any: `newServerR.law`/
    -- `newServerF.law` at `Pm := True`); the linking module passes `EtcdServer.wp_Start` at `none` and, until
    -- `wp_StartL` (`StartLentLinked.lean`), its TEMPORARY `hStartL_tmp` at `some _` (`I_comp_lawsPK1`)
    (hStart : ∀ (L : GooseLocalGS etcdDistGF) (lent : Option (SrvLent etcdDistGF)),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.Start.spec (GF := etcdDistGF) lent srvStopLeft) :
    MemberDiskI.Laws (I_compD c d boot i P) c d boot i where
  first := I_comp_first c d boot i P Hd Hauth Hrb hWAF
  boot := I_comp_boot Wc Dc c d boot i P hW hD hM hok.1 hm hMF hPC hnn
  crash := I_comp_crash c d boot i P hS hKB hR hSB hPR hWA (Nat.le_trans Hrb (by unfold etcdSteps; decide)) hKP
    hBF hCL
  restCrash := I_comp_restCrash c d boot i P hWA (Nat.le_trans Hrb (by unfold etcdSteps; decide))
  newServer := ⟨fun _ => True, I_comp_newServer Wc Dc c d boot i P hNS hNSF,
    fun L lent _ => hStart L lent⟩

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
