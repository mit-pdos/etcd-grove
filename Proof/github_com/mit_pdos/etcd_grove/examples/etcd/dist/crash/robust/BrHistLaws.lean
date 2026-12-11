/- Lean-first (no Rocq counterpart).

# The restart's history holder at the dist level (#92 (C) route (ii), bootfix r4-r5)

The server level (`WalRestartLens.lean`, `walHistLaws`) is abstract over who holds the restart's WAL history between
the first open (`bootstrap.go:695`, etcd fork `ffcd2bf6`) and the caller: code holds `Qa h Hs`, the stage is `Pc` before
the first open and `Pshut Hs` in case (B)'s Close-to-reopen window (`:812-817`). This file is the dist level's instance:
the run's keep slot `brSlotAcc` (`BtRSlotAcc.lean`) with the history in `brHInv` (`BrHist.lean`) and code's view
`brHView`:
* `brQa cl σ Br h Hs`: the stage `.opened γH`, code's view of `Hs` at some synced mark, the invariant at raft's state `S`
  and its durable log view, and the boot read's crash image at `S` (until the reopen; after it, `Hs` does not read
  the boot read `σ`);
* `Pc := Br .closed ∗ £ 1`, `Pshut := Br ∘ .shut`.

`brSlotAcc_walHistLaws` proves the six laws. (open), (settle), (take) and (reopen) are `brSlotAcc`'s steps at `⊤`
(the slot's namespace disjoint from raft's cluster namespace and from `brHN`). (peek) and (rec) open `brHN` inside the
WAL op's atomic update (at `walAuMask`, which holds it): the history is code's view's (the taken side refuted by it,
`brHView_three`); (rec)'s commit moves both halves past the record and extends the per-prefix tie with the record's
read (`brTie_snoc`): case (A)'s `Save(st, nil)` reads `bootFixOf` (`bootFixOf_catchupA`, from Go's `inLog` over the
crash image), case (B)'s snapshot record reads the boot read (`walRead_snoc_snap_above`: its crash image), case (B)'s
`Save(st, nil)` after it reads `bootFixOf` (`bootFixOf_catchupB`, the snapshot record valid by `brRecTie`, raft's
commit below `i` by `brSView_bootFixB_commit`).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtRSlotAcc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixCatchup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section pure
variable [GooseExts]

/-- **Catch-up's hard state is raft's boot law's** (`bootstrap.go:808-811` against `raftBootFix`): at a WAL hard state
holding raft's term and vote. -/
theorem catchUpHS_bootFix (S : RaftState) (hs : HardStateM) (ci : Nat) (i t rt : w64) (hT : hs.Term' = S.term)
    (hV : hs.Vote' = S.vote) :
    (catchUpHS hs i t rt).Term' = (raftBootFix S ci t rt).term ∧
      (catchUpHS hs i t rt).Vote' = (raftBootFix S ci t rt).vote := by
  have hTe : (raftBootFix S ci t rt).term =
      (if uint.Z S.term < uint.Z (if uint.Z t ≤ uint.Z rt then rt else t) then
        (if uint.Z t ≤ uint.Z rt then rt else t) else S.term) := by
    unfold raftBootFix; dsimp only
    by_cases hp : plogTermAt S.base S.ents (W64 ↑ci) = some t
    · rw [if_pos hp]
    · rw [if_neg hp]
  have hVe : (raftBootFix S ci t rt).vote =
      (if uint.Z S.term < uint.Z (if uint.Z t ≤ uint.Z rt then rt else t) then W64 0 else S.vote) := by
    unfold raftBootFix; dsimp only
    by_cases hp : plogTermAt S.base S.ents (W64 ↑ci) = some t
    · rw [if_pos hp]
    · rw [if_neg hp]
  rw [hTe, hVe]
  unfold catchUpHS
  rw [hT, hV]
  by_cases h1 : uint.nat t < uint.nat rt
  · have h1' : uint.Z t ≤ uint.Z rt := by word
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : uint.nat S.term < uint.nat rt
    · have h2' : uint.Z S.term < uint.Z rt := by word
      simp [h2, h2']
    · have h2' : ¬ uint.Z S.term < uint.Z rt := by word
      simp [h2, h2']
  · simp only [h1, ↓reduceIte]
    by_cases h3 : uint.Z t ≤ uint.Z rt
    · have ht : t = rt := by word
      subst ht
      simp only [h3, ↓reduceIte]
      by_cases h2 : uint.nat S.term < uint.nat t
      · have h2' : uint.Z S.term < uint.Z t := by word
        simp [h2, h2']
      · have h2' : ¬ uint.Z S.term < uint.Z t := by word
        simp [h2, h2']
    · simp only [h3, ↓reduceIte]
      by_cases h2 : uint.nat S.term < uint.nat t
      · have h2' : uint.Z S.term < uint.Z t := by word
        simp [h2, h2']
      · have h2' : ¬ uint.Z S.term < uint.Z t := by word
        simp [h2, h2']

/-- **Go's `inLog` from raft's log** (`bootstrap.go:773-776` over the records `σ`, which hold `S`'s log from their base
on): the records' log has the term `t` at `i` exactly when `inLog`. -/
theorem catchUpInLog_of_plog {σ : StorContents} {i t : w64} (hb : σ.b < uint.nat i)
    (h : plogTermAt σ.base σ.ents i = some t) : catchUpInLogσ σ (uint.nat i) t := by
  unfold plogTermAt at h
  have hb' : uint.nat σ.base.index' < uint.nat i := hb
  rw [if_neg (by word), if_neg (by word)] at h
  have hk : (uint.Z i - uint.Z σ.base.index' - 1).toNat = uint.nat i - σ.b - 1 := by
    simp only [StorContents.b]; word
  rw [hk] at h
  refine ⟨hb, ?_, h⟩
  cases he : σ.ents[uint.nat i - σ.b - 1]? with
  | none => rw [he] at h; cases h
  | some e =>
    have := (List.getElem?_eq_some_iff.1 he).1
    simp only [StorContents.last]; omega

/-- **`inLog` gives raft's log the term `t` at `i`** (`plogTermAt_of_storageHolds` over the records' entry). -/
theorem plog_of_catchUpInLog {S : RaftState} {σ : StorContents} {i t : w64} (hold : StorageHoldsHF S σ)
    (hin : catchUpInLogσ σ (uint.nat i) t) : plogTermAt S.base S.ents i = some t := by
  obtain ⟨hb, -, ht⟩ := hin
  have hb' : uint.nat σ.base.index' < uint.nat i := hb
  rw [← plogTermAt_of_storageHolds hold i (by word)]
  cases he : σ.ents[uint.nat i - σ.b - 1]? with
  | none => rw [he] at ht; cases ht
  | some e =>
    rw [he] at ht
    have het : e.Term' = t := Option.some.inj ht
    have hbn : σ.b = uint.nat σ.base.index' := rfl
    rw [plogTermAt_lookup σ.base σ.ents i (uint.nat i - σ.b - 1) e he (by rw [hbn]; word), het]

/-- (bootfix r6) **A history's prefixes from its own length** (`walOkFrom` at the full length: the history itself). -/
theorem walOkFrom_len {Hs : WalHist} (hr : (walRead Hs).isSome) (hcl : walCommitLe Hs) (hm : walCommitMono Hs)
    (hidx : walIdxLe (2 ^ 61 - 1) Hs) : walOkFrom Hs.length Hs := by
  intro j h1 h2
  have hj : j = Hs.length := Nat.le_antisymm h2 h1
  subst hj
  rw [List.take_length]
  exact ⟨hr, hcl, hm, hidx⟩

/-- (bootfix r6) **Catch-up leaves no dangling live snapshot record** (`bootRestartS`'s post row): the restart's
history has none (`walNoDangling_restartHist`); catch-up's save raises the commit to `ci` above the old one, and case
(B)'s snapshot record is at `ci` itself. -/
theorem walNoDangling_catchUpRes {σ : StorContents} {Hs : WalHist} {ci t rt : w64} {cs : ConfStateM} {al : Bool}
    (hr : walRead Hs = some σ) (hm : walCommitMono Hs) (hc : σ.commit < uint.nat ci) :
    walNoDangling (catchUpRes σ Hs ci t rt cs al).2 := by
  have hne := catchUpHS_ne σ.hs ci t rt (by omega)
  have hND := walNoDangling_restartHist hm
  have hσ := walRead_hs hr
  have hlast0 : uint.nat (walLastHS (walRestartHist Hs)).Commit' = σ.commit := by
    have e : walLastHS (walRestartHist Hs) = walLastHS Hs := by
      unfold walRestartHist; split
      · exact walLastHS_snoc_drop _ _
      · rfl
    rw [e, ← hσ]; rfl
  have hst : ∀ T : WalHist, walLastHS (T ++ [WalOpG.save (catchUpHS σ.hs ci t rt) []]) =
      catchUpHS σ.hs ci t rt := by
    intro T; rw [walLastHS_snoc_saveP]; unfold phsNext; exact if_neg hne
  unfold catchUpRes
  split
  · intro m al' hl
    rw [walLive_snoc_save, List.mem_append] at hl
    rw [hst, catchUpHS_commit]
    rcases hl with hl | hl
    · have := hND m al' hl; omega
    · simp at hl
  · intro m al' hl
    have e : walRestartHist Hs ++
        [WalOpG.snap (catchUpMeta cs ci t) al, WalOpG.save (catchUpHS σ.hs ci t rt) []] =
        walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs ci t) al] ++
          [WalOpG.save (catchUpHS σ.hs ci t rt) []] := by simp
    rw [e] at hl ⊢
    rw [walLive_snoc_save, walLive_snoc_snap, List.mem_append, List.mem_append] at hl
    rw [hst, catchUpHS_commit]
    rcases hl with (hl | hl) | hl
    · have := hND m al' hl; omega
    · simp only [List.mem_singleton, WalOpG.snap.injEq] at hl
      rw [hl.1]; exact Nat.le_refl _
    · simp at hl

open Iris.Std Fs WalFs in
/-- (bootfix r6) **The restart slot's namespace rows read as masks** (`bootRestartS`'s pure pre: the slot inside the
WAL ops' mask beside the store's, disjoint from `brHN` and raft's cluster namespace): the store's lens's
`walStoreN ⊆ ⊤ \ Ns`, and `brSlotAcc_walHistLaws`' `hClu`, `hBN`, `hsub`. -/
theorem brNs_masks {Ns : Namespace} (h1 : (↑Ns : CoPset) ⊆ walAuMask \ ↑walStoreN)
    (h2 : (↑Ns : CoPset) ## ↑brHN) (h3 : (↑Ns : CoPset) ## ↑srvClusterN) :
    (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns ∧ (↑srvClusterN : CoPset) ⊆ ⊤ \ ↑Ns ∧ (↑brHN : CoPset) ⊆ ⊤ \ ↑Ns ∧
      (↑brHN : CoPset) ⊆ walAuMask := by
  have e1 : (↑brHN : CoPset) ## ↑osN := ndot_ne_disjoint nroot (by decide)
  have e2 : (↑brHN : CoPset) ## ↑osShN := ndot_ne_disjoint nroot (by decide)
  have e3 : (↑brHN : CoPset) ## ↑walN := ndot_ne_disjoint nroot (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => (LawfulSet.mem_diff.1 (h1 p hn)).2 hp⟩
  · intro p hp
    exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h3 p ⟨hn, hp⟩⟩
  · intro p hp
    exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h2 p ⟨hn, hp⟩⟩
  · intro p hp
    exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
      ⟨CoPset.mem_full, fun hn => e1 p ⟨hp, hn⟩⟩, fun hn => e2 p ⟨hp, hn⟩⟩, fun hn => e3 p ⟨hp, hn⟩⟩

end pure

section iprop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Raft's case-(B) premise from its durable log view** (`raftState_bootFixB_commit` over `brSView`): a commit at or
past `ci` puts the committed entry `e` at `ci` in `S`'s log. -/
theorem brSView_bootFixB_commit (cl : Cluster) (S : RaftState) (l : List LogEntry) (ci : Nat) (e : LogEntry)
    (hpos : 0 < ci) (hl : l[ci - 1]? = some e) (hbase : uint.Z S.base.index' < ci) :
    brSView (GF := GF) cl S ∗ isCommittedLogLb cl l ⊢
      ⌜plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci⌝ := by
  iintro ⟨#HSv, #Hl⟩
  iunfold brSView at HSv
  icases HSv with ⟨%fp, %hf, #Hc⟩
  ihave %Hag := isCommittedLogLb_agree cl l (strip ((fp ++ S.ents).take (uint.nat S.commit))) $$ [$Hl $Hc]
  ipureintro
  intro hne
  apply Classical.byContradiction
  intro hge
  apply hne
  have hge' : ci ≤ uint.nat S.commit := by omega
  have hlen : (strip ((fp ++ S.ents).take (uint.nat S.commit))).length = uint.nat S.commit := by
    simp only [strip, List.length_map, List.length_take, Nat.min_eq_left hf.2.2]
  have hda := replayDurAgrees S fp _ hf.1 hf.2.1 (List.prefix_refl _)
  have hlS : (strip ((fp ++ S.ents).take (uint.nat S.commit)))[ci - 1]? = some e := by
    rcases Hag with h | h
    · exact prefix_lookup_Some hl h
    · have hlt : ci - 1 < (strip ((fp ++ S.ents).take (uint.nat S.commit))).length := by omega
      obtain ⟨x, hx⟩ : ∃ x, (strip ((fp ++ S.ents).take (uint.nat S.commit)))[ci - 1]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      have := prefix_lookup_Some hx h
      rw [hl] at this
      cases this
      exact hx
  have hb : uint.nat S.base.index' ≤ ci - 1 + 1 := by
    have := uint_nat_eq S.base.index'; omega
  have := hda (ci - 1) e hb hlS
  have hI : W64 (((ci - 1 : Nat) : Int) + 1) = W64 ci := by
    congr 1; omega
  rw [hI] at this
  exact this

/-- **The per-prefix tie past one record** (`brHBody`'s, from the synced mark `m0` on): the prefixes of `Hc` keep
theirs, the whole reads `σ0`, tied. -/
theorem brTie_snoc (cl : Cluster) (S : RaftState) (Hc : WalHist) (op : WalOp) (m0 : Nat) (σ0 : StorContents)
    (hr : walRead (Hc ++ [op]) = some σ0) :
    ⊢ (∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ Hc.length⌝ -∗ ∃ σ1 : StorContents, ⌜walRead (Hc.take j) = some σ1⌝ ∗
        (wal.crashImageR (GF := GF) cl S σ1 ∨ bootFixOf cl S σ1)) -∗
      (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) -∗
      ∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ (Hc ++ [op]).length⌝ -∗ ∃ σ1 : StorContents,
        ⌜walRead ((Hc ++ [op]).take j) = some σ1⌝ ∗ (wal.crashImageR cl S σ1 ∨ bootFixOf cl S σ1) := by
  iintro Hold #Hn %j %hj
  by_cases hj0 : j ≤ Hc.length
  · rw [List.take_append_of_le_length hj0]
    iapply Hold
    ipureintro; exact ⟨hj.1, hj0⟩
  · have hjl : (Hc ++ [op]).length ≤ j := by simp at hj ⊢; omega
    rw [List.take_of_length_le hjl]
    iexists σ0
    iframe Hn
    ipureintro; exact hr

/-- **The tie of catch-up's record's read** (the r3 table): case (A)'s `Save(st, nil)` reads `bootFixOf`
(`bootFixOf_catchupA`: Go's `inLog` over the crash image `S`/`σ`, the pair's committed entry, its certified raft term);
case (B)'s snapshot record reads `σ` itself (its crash image); case (B)'s `Save(st, nil)` after it reads `bootFixOf`
(`bootFixOf_catchupB`: the record valid by `brRecTie`, raft's commit below `i` by `brSView_bootFixB_commit`). -/
theorem brRec_newTie (cl : Cluster) (S : RaftState) (σ : StorContents) (Ho : WalHist) (i t rt : w64)
    (cs : ConfStateM) (al : Bool) (D : backend.Data) (Hc : WalHist) (op : WalOp) (σ0 : StorContents)
    (hσ : walRead Ho = some σ) (hm : walCommitMono Ho) (hc : σ.commit < uint.nat i) (hrt : rt ≠ W64 0)
    (hcs : v3ConfStateIs D cs) (hk : catchUpRecCase Ho σ i t rt cs al Hc op)
    (hr : walRead (Hc ++ [op]) = some σ0) :
    wal.crashImageR (GF := GF) cl S σ ∗ brSView cl S ∗ srvCIPair cl i t ∗ srvRtCert cl i rt ∗ brRecTie cl σ i t D ⊢
      wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0 := by
  iintro ⟨#Hci, #HSv, #Hp, #Hr, #Htie⟩
  ihave #Hci' := Hci
  iunfold wal.crashImageR at Hci'
  icases Hci' with ⟨%hcr, -, -⟩
  obtain ⟨hold, -⟩ := hcr
  icases srvCIPair_rtCert_bridge cl i t rt $$ [Hp Hr] with ⟨%l, %e, %c, #Hl, #Hct, %hp⟩
  · isplitl []
    · iexact Hp
    · iexact Hr
  obtain ⟨hpos, hl, het, hle⟩ := hp
  have hH0 : walRead (walRestartHist Ho) = some σ := by rw [walRead_restartHist]; exact hσ
  have hL := catchUp_lastHS_restart (Hs := Ho) hσ
  have hlive := walNoDangling_restartHist hm
  have hci64 : uint.nat i < 2 ^ 64 := by word
  have hiW : (W64 (uint.nat i : Int)) = i := by word
  have hle' : uint.nat i ≤ uint.nat c := by word
  have hbc : σ.b ≤ σ.commit := hold.2.2.2.2.2.1
  have hsb : uint.Z S.base.index' ≤ uint.Z σ.base.index' := hold.1
  have hσb : σ.b = uint.nat σ.base.index' := rfl
  have hσc : σ.commit = uint.nat σ.hs.Commit' := rfl
  rcases hk with ⟨hHc, hop, hin⟩ | ⟨hHc, hop, hnin⟩ | ⟨hHc, hop, hnin⟩
  · -- case (A): `Save(st, nil)` on the opened history
    subst hHc hop
    have hst := catchUpHS_bootFix S σ.hs (uint.nat i) i t rt hold.2.2.2.1 hold.2.2.2.2.1
    rw [walRead_snoc_save_above _ _ σ hH0 (by rw [hL, catchUpHS_commit]; omega)
      (catchUpHS_ne σ.hs i t rt hpos) hlive] at hr
    obtain rfl := Option.some.inj hr
    have hA := plog_of_catchUpInLog hold hin
    have hb1 : uint.nat σ.base.index' < uint.nat i := hin.1
    have hbase : uint.Z S.base.index' < (uint.nat i : Int) := by word
    iright
    iapply (bootFixOf_catchupA cl S σ l (uint.nat i) e (catchUpHS σ.hs i t rt) rt c hpos hci64 hl
      hbase (by rw [hiW, het]; exact hA) hc hin.2.1 hle' hrt
      ⟨by rw [catchUpHS_commit, hiW], by rw [het]; exact hst.1, by rw [het]; exact hst.2⟩) $$ Hci Hl Hct
  · -- case (B)'s snapshot record: the read unchanged
    subst hHc hop
    rw [walRead_snoc_snap_above _ _ _ (by rw [hL]; exact hc), hH0] at hr
    obtain rfl := Option.some.inj hr
    ileft; iexact Hci
  · -- case (B)'s `Save(st, nil)` after the snapshot record
    subst hHc hop
    have hmI : (catchUpMeta cs i t).Index' = i := rfl
    have hmT : (catchUpMeta cs i t).Term' = t := rfl
    rw [List.append_assoc, List.singleton_append,
      walRead_snoc_snap_save _ _ _ _ σ hH0 (by rw [hL, hmI]; exact hc) (by rw [catchUpHS_commit, hmI]) hlive] at hr
    obtain rfl := Option.some.inj hr
    have hst := catchUpHS_bootFix S σ.hs (uint.nat (catchUpMeta cs i t).Index') i t rt hold.2.2.2.1
      hold.2.2.2.2.1
    have hb2 : uint.nat σ.base.index' < uint.nat i := by rw [← hσb]; omega
    have hbase : uint.Z S.base.index' < uint.nat i := by word
    have hB : plogTermAt S.base S.ents (catchUpMeta cs i t).Index' ≠ some (catchUpMeta cs i t).Term' := by
      rw [hmI, hmT]
      intro h
      apply hnin
      apply catchUpInLog_of_plog (by rw [hσb]; exact hb2)
      rw [plogTermAt_of_storageHolds hold i (by word)]
      exact h
    ihave %hcB0 := brSView_bootFixB_commit cl S l (uint.nat i) e hpos hl hbase $$ [HSv Hl]
    · isplitl []
      · iexact HSv
      · iexact Hl
    have hcB : uint.nat S.commit < uint.nat (catchUpMeta cs i t).Index' := by
      rw [hmI]; apply hcB0; rw [hiW, het, ← hmI, ← hmT]; exact hB
    iunfold brRecTie at Htie
    have hpv : σ.commit < uint.nat i ∧ ¬ catchUpInLogσ σ (uint.nat i) t ∧ v3ConfStateIs D cs := ⟨hc, hnin, hcs⟩
    ihave #HV := Htie $$ %cs %hpv
    iright
    iapply (bootFixOf_catchupB cl S (catchUpMeta cs i t) (catchUpHS σ.hs i t rt) rt c (by rw [hmI]; omega) hB hcB
      (by rw [hmI]; exact hle') hrt ⟨by rw [catchUpHS_commit, hmI], hst.1, hst.2⟩) $$ HV Hct

/-- **(rec)'s update inside `brHN`** (the history is code's view's; the commit moves both halves past the record and
extends the tie with the record's read, tied). -/
theorem brHInv_recAU (cl : Cluster) (S : RaftState) (h : WalH GF) (γH γtk : GName) (Hc : WalHist) (op : WalOp)
    (m0 : Nat) (σ0 : StorContents) (P : IProp GF) (Q : WalHist → IProp GF)
    (hsub : (↑brHN : CoPset) ⊆ WalFs.walAuMask) (hr : walRead (Hc ++ [op]) = some σ0)
    (hok : walCommitLe (Hc ++ [op]) ∧ walCommitMono (Hc ++ [op]) ∧ walIdxLe (2 ^ 61 - 1) (Hc ++ [op])) :
    brHInv cl S h γH γtk ∗ brHView γH Hc m0 ∗ (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) ∗ P ∗
      (∀ H : WalHist, ⌜H = Hc ∧ walHistFacts h (H ++ [op])⌝ -∗ brHView γH (H ++ [op]) m0 -∗ P -∗ Q H) ⊢
    AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }> @ WalFs.walAuMask, ∅
      <{ walHistH h (Hs ++ [op]) true, COMM Q Hs }> := by
  refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
  iintro ⟨-, ⟨#HI, Hv, #Hn, HP, Hw⟩⟩
  unfold atomic_acc
  ihave #HI' := HI
  iunfold brHInv at HI'
  iunfold brHBody at HI'
  imod inv_acc hsub $$ HI' with ⟨Hb, Hclose⟩
  icases Hb with (⟨%Hs, %m1, >HH, >Hv1, >Hlb, >%hp1, Htie⟩ | ⟨>Htk, %Hs1, %Hs2, %m1, %m2, >Hv1, >Hv2⟩)
  rotate_left
  · iexfalso
    iapply brHView_three γH Hc Hs1 Hs2 m0 m1 m2
    iframe Hv Hv1 Hv2
  icases brHView_agreeK γH Hc Hs m0 m1 $$ [Hv Hv1] with ⟨%he, Hv, Hv1⟩
  · iframe Hv Hv1
  obtain ⟨rfl, rfl⟩ := he
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hcl2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists Hc
  iframe HH
  isplit
  · iintro HH
    imod Hcl2
    imod Hclose $$ [HH Hv1 Hlb Htie] with -
    · inext
      ileft
      iexists Hc, m0
      iframe HH Hv1 Hlb Htie
      ipureintro; exact hp1
    imodintro
    iframe HI Hv Hn HP Hw
  · iintro HH
    imod Hcl2
    icases walHistH_facts h _ true $$ HH with ⟨HH, %hf⟩
    imod brHView_update γH Hc Hc (Hc ++ [op]) m0 m0 m0 $$ Hv Hv1 with ⟨Hv, Hv1⟩
    have hok' : m0 ≤ (Hc ++ [op]).length ∧ walOkFrom m0 (Hc ++ [op]) := by
      refine ⟨by simp; omega, ?_⟩
      intro j h1 h2
      by_cases hj : j ≤ Hc.length
      · rw [List.take_append_of_le_length hj]; exact hp1.2 j h1 hj
      · have hjl : (Hc ++ [op]).length ≤ j := by simp at h2 ⊢; omega
        rw [List.take_of_length_le hjl]
        exact ⟨by rw [hr]; rfl, hok.1, hok.2.1, hok.2.2⟩
    imod Hclose $$ [HH Hv1 Hlb Htie] with -
    · inext
      ileft
      iexists (Hc ++ [op]), m0
      iframe HH Hv1 Hlb
      isplitr
      · ipureintro; exact hok'
      iapply (brTie_snoc cl S Hc op m0 σ0 hr) $$ Htie Hn
    have hHf : Hc = Hc ∧ walHistFacts h (Hc ++ [op]) := ⟨rfl, hf⟩
    imodintro
    iapply Hw $$ %Hc %hHf Hv HP

/-- **(peek)'s update inside `brHN`** (the identity, at the history code's view names). -/
theorem brHInv_peekAU (cl : Cluster) (S : RaftState) (h : WalH GF) (γH γtk : GName) (Hc : WalHist) (m0 : Nat)
    (P : IProp GF) (Q : WalHist → IProp GF) (hsub : (↑brHN : CoPset) ⊆ WalFs.walAuMask) :
    brHInv cl S h γH γtk ∗ brHView γH Hc m0 ∗ P ∗ (brHView γH Hc m0 -∗ P -∗ Q Hc) ⊢
    AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
      <{ walHistH h Hs s, COMM Q Hs }> := by
  refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
  iintro ⟨-, ⟨#HI, Hv, HP, Hw⟩⟩
  unfold atomic_acc
  ihave #HI' := HI
  iunfold brHInv at HI'
  iunfold brHBody at HI'
  imod inv_acc hsub $$ HI' with ⟨Hb, Hclose⟩
  icases Hb with (⟨%Hs, %m1, >HH, >Hv1, >Hlb, >%hp1, Htie⟩ | ⟨>Htk, %Hs1, %Hs2, %m1, %m2, >Hv1, >Hv2⟩)
  rotate_left
  · iexfalso
    iapply brHView_three γH Hc Hs1 Hs2 m0 m1 m2
    iframe Hv Hv1 Hv2
  icases brHView_agreeK γH Hc Hs m0 m1 $$ [Hv Hv1] with ⟨%he, Hv, Hv1⟩
  · iframe Hv Hv1
  obtain ⟨rfl, rfl⟩ := he
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hcl2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists Hc, true
  iframe HH
  isplit
  · iintro HH
    imod Hcl2
    imod Hclose $$ [HH Hv1 Hlb Htie] with -
    · inext
      ileft
      iexists Hc, m0
      iframe HH Hv1 Hlb Htie
      ipureintro; exact hp1
    imodintro
    iframe HI Hv HP Hw
  · iintro HH
    imod Hcl2
    imod Hclose $$ [HH Hv1 Hlb Htie] with -
    · inext
      ileft
      iexists Hc, m0
      iframe HH Hv1 Hlb Htie
      ipureintro; exact hp1
    imodintro
    iapply Hw $$ Hv HP

end iprop

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- (#92 (C) route (ii)) **Code's view of the restart's history at the dist level** (`walHistLaws`' `Qa`): the stage
`.opened γH`, code's half of the history ghost at `Hs` (some synced mark), the history's invariant at raft's state
`S` and raft's durable log view at `S`; and the boot read `σ`'s crash image at `S`, or (after case (B)'s reopen, where
`S` is the reopened slot's) `Hs` not reading `σ`. -/
def brQa (cl : Cluster) (σ : StorContents) (Br : BrSt → IProp GF) (h : WalH GF) (Hs : WalHist) : IProp GF :=
  iprop(∃ (γH : GName) (m0 : Nat) (S : RaftState) (γtk : GName), Br (.opened γH) ∗ brHView γH Hs m0 ∗
    brHInv cl S h γH γtk ∗ brSView cl S ∗ (wal.crashImageR cl S σ ∨ ⌜walRead Hs ≠ some σ⌝))

/-- (bootfix r6) **Code's witness extra at the restart's first open, at the dist instance** (`walRWB`'s `Pl` in
`bootRestartS.kept_holds`/`recover_holds`): the stage `.closed` with its credit, and the history holder's laws at
`brQa` (`brSlotAcc_walHistLaws`). -/
abbrev brPl (cl : Cluster) (Ns : Namespace) (a : WalA GF) (γhw γhw2 : GName) (Ho : WalHist) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Br : BrSt → IProp GF) : IProp GF :=
  iprop(iprop(Br .closed ∗ £ 1) ∗
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa cl σ Br))

/-- (#92 (C) route (ii), bootfix r5) **The run's keep slot and the record tie are the history holder** (the file
header): `walHistLaws` at `Pc := Br .closed ∗ £ 1`, `Pshut := Br ∘ .shut`, `Qa := brQa`. The boot read `σ` of the
read history `Ho` (its files' facts), `i` within the index bound, the backend's pair `srvCIPair cl i t` when it is ahead; the slot's
namespace beside raft's cluster namespace and `brHN`, and `brHN` inside the WAL ops' mask. -/
theorem brSlotAcc_walHistLaws (cl : Cluster) (Ns : Namespace) (a : WalA GF) (γhw γhw2 : GName) (Ho : WalHist)
    (σ : StorContents) (i t : w64) (D : backend.Data) (Br : BrSt → IProp GF)
    (hσ : walRead Ho = some σ) (hcl : walCommitLe Ho) (hm : walCommitMono Ho) (hidx : walIdxLe (2 ^ 61 - 1) Ho)
    (hrf : walReadFacts σ) (hi : uint.nat i ≤ 2 ^ 61 - 1)
    (hClu : (↑srvClusterN : CoPset) ⊆ ⊤ \ ↑Ns) (hBN : (↑brHN : CoPset) ⊆ ⊤ \ ↑Ns)
    (hsub : (↑brHN : CoPset) ⊆ WalFs.walAuMask) :
    brSlotAcc cl Ns a γhw γhw2 Ho Br ∗ brRecTie cl σ i t D ∗ (⌜uint.nat i ≤ σ.commit⌝ ∨ srvCIPair cl i t) ⊢
      walHistLaws Ns a γhw γhw2 Ho cl σ i t D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa cl σ Br) := by
  iintro ⟨⟨#Hop, #Hse, #Hcl, #Hre⟩, #Htie, #Hp⟩
  have hH0 : walRead (walRestartHist Ho) = some σ := by rw [walRead_restartHist]; exact hσ
  have hE : (↑Ns : CoPset) ⊆ ⊤ ∧ (↑srvClusterN : CoPset) ⊆ ⊤ \ ↑Ns := ⟨CoPset.subseteq_top, hClu⟩
  unfold walHistLaws
  isplitr
  · -- (open)
    iintro !> ⟨HBr, Hlc⟩ Hnc
    imod Hop $$ %⊤ %hE HBr Hlc Hnc with ⟨Hnc, Hq, Hk⟩
    imodintro
    iframe Hnc Hq
    iintro %h %Hs0 %hp HS Hkp HH Hsy
    imod Hk $$ %h %Hs0 %hp HS Hkp HH Hsy with ⟨%γH, HBr, Hv, %S, %γtk, %σ0, %hσ0, #HI, #HSv, #Hci⟩
    have e : σ0 = σ := by
      rw [hp.2.1, hσ] at hσ0; exact (Option.some.inj hσ0).symm
    subst e
    imodintro
    iunfold brQa
    iexists γH, Hs0.length, S, γtk
    iframe HBr Hv HI HSv
    ileft; iexact Hci
  isplitr
  · -- (settle)
    iintro !> %h %Hc %ha HQ HS Hp2 Hnc
    iunfold brQa at HQ
    icases HQ with ⟨%γH, %m0, %S, %γtk, HBr, Hv, #HI, #HSv, Hcr⟩
    have hE2 : (↑Ns : CoPset) ⊆ ⊤ ∧ h.toWalA = a := ⟨CoPset.subseteq_top, ha⟩
    imod Hse $$ %⊤ %h %γH %hE2 HBr HS Hp2 Hnc with ⟨Hnc, Hp2, Hq2, Hk⟩
    imodintro
    iframe Hnc Hp2 Hq2
    iintro HS2
    imod Hk $$ HS2 with HBr
    imodintro
    iunfold brQa
    iexists γH, m0, S, γtk
    iframe HBr Hv HI HSv Hcr
  isplitr
  · -- (rec)
    iintro !> %h %Hc %op %σ0 %rt %cs %al %R %hpre #Hrc HQ HR
    obtain ⟨hc, hrt, hcs, hk, hr⟩ := hpre
    icases Hp with (%hle | #Hp)
    · exfalso; omega
    have hHc : walRead Hc = some σ := by
      rcases hk with ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩
      · rw [e]; exact hH0
      · rw [e]; exact hH0
      · rw [e, walRead_snoc_snap_above _ _ _ (by rw [catchUp_lastHS_restart hσ]; exact hc)]; exact hH0
    have hokN : walCommitLe (Hc ++ [op]) ∧ walCommitMono (Hc ++ [op]) ∧ walIdxLe (2 ^ 61 - 1) (Hc ++ [op]) := by
      have hR := catchUpRes_hist (cs := cs) (al := al) (rt := rt) (t := t) hσ hrf hcl hm hidx hc hi
      unfold catchUpRes at hR
      rcases hk with ⟨e1, e2, hin⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, hnin⟩
      · subst e1 e2; rw [if_pos hin] at hR; exact hR
      · subst e1 e2
        exact ⟨walCommitLe_snoc_snap _ _ ((walCommitLe_restartHist Ho).2 hcl) hH0,
          walCommitMono_snoc_snap _ _ (walCommitMono_restartHist hm),
          walIdxLe_snoc_snap (walIdxLe_restartHist.2 hidx) hi⟩
      · subst e1 e2; rw [if_neg hnin] at hR
        simp only [List.append_assoc, List.singleton_append]
        exact hR
    iunfold brQa at HQ
    icases HQ with ⟨%γH, %m0, %S, %γtk, HBr, Hv, #HI, #HSv, Hcr⟩
    icases Hcr with (#Hci | %hne)
    rotate_left
    · iexfalso; ipureintro; exact hne hHc
    ihave #Hn := brRec_newTie cl S σ Ho i t rt cs al D Hc op σ0 hσ hm hc hrt hcs hk hr $$ [Hci HSv Hp Hrc Htie]
    · iframe Hci HSv Hp Hrc Htie
    iapply (brHInv_recAU cl S h γH γtk Hc op m0 σ0 iprop(Br (.opened γH) ∗ R)
      (fun H => iprop(⌜H = Hc ∧ walHistFacts h (H ++ [op])⌝ ∗ brQa cl σ Br h (H ++ [op]) ∗ R)) hsub hr hokN)
    iframe HI Hv Hn HBr HR
    iintro %H %hH Hv ⟨HBr, HR⟩
    obtain ⟨rfl, hf⟩ := hH
    isplitr
    · ipureintro; exact ⟨rfl, hf⟩
    iframe HR
    iunfold brQa
    iexists γH, m0, S, γtk
    iframe HBr Hv HI HSv
    ileft; iexact Hci
  isplitr
  · -- (peek)
    iintro !> %h %Hc %R HQ HR
    iunfold brQa at HQ
    icases HQ with ⟨%γH, %m0, %S, %γtk, HBr, Hv, #HI, #HSv, Hcr⟩
    iapply (brHInv_peekAU cl S h γH γtk Hc m0
      iprop(Br (.opened γH) ∗ (wal.crashImageR cl S σ ∨ ⌜walRead Hc ≠ some σ⌝) ∗ R)
      (fun H => iprop(⌜H = Hc⌝ ∗ brQa cl σ Br h H ∗ R)) hsub)
    iframe HI Hv HBr Hcr HR
    iintro Hv ⟨HBr, Hcr, HR⟩
    isplitr
    · ipureintro; rfl
    iframe HR
    iunfold brQa
    iexists γH, m0, S, γtk
    iframe HBr Hv HI HSv Hcr
  isplitr
  · -- (take)
    iintro !> %h %Hc %ha HQ HS Hp2 Hsy Hlc Hnc
    iunfold brQa at HQ
    icases HQ with ⟨%γH, %m0, %S, %γtk, HBr, Hv, -, -, -⟩
    have hE3 : (↑Ns : CoPset) ⊆ ⊤ ∧ (↑brHN : CoPset) ⊆ ⊤ \ ↑Ns ∧ h.toWalA = a := ⟨CoPset.subseteq_top, hBN, ha⟩
    iapply Hcl $$ %⊤ %h %γH %Hc %m0 %hE3 HBr Hv HS Hp2 Hsy Hlc Hnc
  · -- (reopen)
    iintro !> %Hs HBr Hlc Hnc
    imod Hre $$ %⊤ %Hs %hE HBr Hlc Hnc with ⟨Hnc, Hq2, Hold, Hk⟩
    imodintro
    iframe Hnc Hq2 Hold
    iintro %h %Hs0 %hp HS Hkp HH Hsy
    have hp' : h.toWalA = a ∧ walRead Hs0 = walRead Hs ∧ walOkFrom Hs0.length Hs0 := ⟨hp.1, hp.2.1, hp.2.2.1⟩
    imod Hk $$ %h %Hs0 %hp' HS Hkp HH Hsy with ⟨%γH, HBr, Hv, %S, %γtk, #HI, #HSv⟩
    imodintro
    iunfold brQa
    iexists γH, Hs0.length, S, γtk
    iframe HBr Hv HI HSv
    iright; ipureintro; exact hp.2.2.2.2

/-- **Catch-up keeps the dangling records valid** (`bootRestartS`'s post row `walDanglingValid … Hs'` from the pre's
at `o.Hs`): catch-up's records are the restart's drop, a save committing at `i` above the old commit, and in case (B)
a snapshot record at `i` itself, so not above the new commit; every older snapshot record above the new commit was
above the old one. -/
theorem walDanglingValid_catchUp (cl : Cluster) (sl : Option GName) {σ σ' : StorContents} {Hs Hs' : WalHist}
    {i t : w64} {D : backend.Data} (hr : walRead Hs = some σ) (hrel : catchUpRel σ Hs i t D σ' Hs') :
    walDanglingValid (GF := GF) cl sl Hs ⊢ walDanglingValid cl sl (walRestartHist Hs') := by
  rcases hrel with ⟨-, -, hE⟩ | ⟨hc, rt, cs, al, -, -, hres⟩
  · rw [hE]; exact walDanglingValid_restartHist cl sl Hs
  have hHs' : Hs' = (catchUpRes σ Hs i t rt cs al).2 := congrArg Prod.snd hres
  have hnd : walRestartHist Hs' = Hs' := by rw [hHs']; exact catchUpRes_restartHist hr hc
  have hne := catchUpHS_ne σ.hs i t rt (by omega)
  have hσ := walRead_hs hr
  have hσc : σ.commit = uint.nat σ.hs.Commit' := rfl
  have hlast : ∀ T : WalHist, walLastHS (T ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) =
      catchUpHS σ.hs i t rt := by
    intro T; rw [walLastHS_snoc_saveP]; unfold phsNext; exact if_neg hne
  have hpure : ∀ (m : SnapshotMetadataM) (al' : Bool),
      WalOpG.snap m al' ∈ Hs' ∧ uint.nat (walLastHS Hs').Commit' < uint.nat m.Index' →
      WalOpG.snap m al' ∈ Hs ∧ uint.nat (walLastHS Hs).Commit' < uint.nat m.Index' := by
    intro m al' ⟨hm, hlt⟩
    have hold : uint.nat (walLastHS Hs).Commit' < uint.nat i := by rw [← hσ, ← hσc]; exact hc
    rw [hHs'] at hm hlt
    unfold catchUpRes at hm hlt
    by_cases hin : catchUpInLogσ σ (uint.nat i) t
    · rw [if_pos hin] at hm hlt
      rw [hlast, catchUpHS_commit] at hlt
      refine ⟨?_, by omega⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact walRestartHist_snap_mem hm
      · simp at hm
    · rw [if_neg hin] at hm hlt
      have e : walRestartHist Hs ++
          [WalOpG.snap (catchUpMeta cs i t) al, WalOpG.save (catchUpHS σ.hs i t rt) []] =
          walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs i t) al] ++
            [WalOpG.save (catchUpHS σ.hs i t rt) []] := by simp
      rw [e, hlast, catchUpHS_commit] at hlt
      refine ⟨?_, by omega⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact walRestartHist_snap_mem hm
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
        rcases hm with hm | hm
        · cases hm
          exact absurd hlt (by have : (catchUpMeta cs i t).Index' = i := rfl; rw [this]; omega)
        · cases hm
  rw [hnd]
  iintro #H
  iunfold walDanglingValid at H
  iunfold walDanglingValid
  imodintro
  iintro %m %al' %hm
  iapply H
  ipureintro
  exact hpure m al' hm

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial
