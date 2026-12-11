/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2; branch `robust-scaffold-data3/2026-12-09`, not for landing).** The data component's crash
law (`dataBodyCrashAt`, `DataRep.lean`) by sub-state: `first` from the directories' claims in route (A)'s shape
(`dataClA`, the route-(A) variant of `DataLeftCrash.lean`'s `dataLeft0_crashG`), the `db` row's crash keeping its data
(`dbKeepF_crashD`) and the snapshot directory's crash law (`snapDir_crash_law_holds`, its invariant read from the pinned
handle, `dataSnap_crash`); `moved` from the claims left after the backend's move (`dataClM`), the durable spine and the
open backend's crash over `cmtInvKc` from its pinned handle (`dataBk_crash`, `memberBackend_law_KeepB`'s first phase);
`run` as `moved` for the file (or, closed, `fileHoldsMDurS_crash`), with the born member's names made again at the new
generation (`dataSnapOpen`, `dataDbNameFresh`); `opened` from `first`'s claims and the crash-mode open's record (`dataRec_crash`,
`dbOpenF_crash`'s steps over the pinned `recHandle`), the file's outcome as `moved`'s. Defs tier.

**Sorries**: listed in `robust/SCAFFOLD.md`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataLeftCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The crash outcomes of `first` (pure) -/

section pure
variable [GooseExts]

/-- A crash that loses `db`: an outcome at rest whose `db` reads as `∅`. -/
theorem first_out_gone {d : DataAbs} {Dd : backend.Data} (_h1 : dataFirstTie d Dd)
    (hz : d.db.getD ∅ = ∅ ∨ d.pend = some ∅) :
    ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db.getD ∅ = ∅ := by
  by_cases hpe : d.pend = some ∅
  · exact ⟨{ d with db := some ∅, pend := none }, .inr ⟨∅, hpe, rfl⟩, rfl, rfl⟩
  · exact ⟨{ d with pend := none }, .inl rfl, rfl, hz.resolve_right hpe⟩

/-- A crash that keeps `db`: an outcome at rest at the row's data. -/
theorem first_out_kept {d : DataAbs} {Dd : backend.Data} (h1 : dataFirstTie d Dd) :
    ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db.getD ∅ = Dd := by
  rcases h1 with h1 | ⟨-, hp⟩
  · exact ⟨{ d with pend := none }, .inl rfl, rfl, h1.1⟩
  · exact ⟨{ d with db := some Dd, pend := none }, .inr ⟨Dd, hp, rfl⟩, rfl, rfl⟩

/-- (D1b) **A first start's crash keeps `db` or leaves it reading as `∅`** (its pending write is `init`'s, at `∅`). -/
theorem first_db_out {d d' : DataAbs} {Dd : backend.Data}
    (h1 : d.db.getD ∅ = Dd ∧ (d.pend = none ∨ d.pend = some ∅)) (hc : dataAbsCrash d d') :
    d'.db = d.db ∨ d'.db.getD ∅ = ∅ := by
  rcases hc with rfl | ⟨X, hX, rfl⟩
  · exact .inl rfl
  · right
    rcases h1.2 with h | h <;> rw [h] at hX <;> cases hX
    rfl

theorem namesOf_cur_mem (V : Hist) (j : Ino) (N : NameSet) (b : GoString) (hb : N.Mem b) :
    (namesOf V j N).cur !! b = V.now.entry j b := by
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ hb, entsOf_lookup]

theorem namesOf_except_cur' (V : Hist) (j : Ino) (b : GoString) :
    (namesOf V j (.except [])).cur !! b = V.now.entry j b :=
  namesOf_cur_mem V j _ b (by simp [NameSet.Mem])

theorem snapDBName_ne_db (i : w64) : snap.snapDBName i ≠ go!"db" := by
  intro h
  have := congrArg List.length h
  rw [bootSnap.snapDBName_length] at this
  simp at this

private theorem valAfter_log_skip (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hx : ¬ K x) : (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_neg (by simp [hx])]
  simp

private theorem valAfter_log_take (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_pos (by simp [hK, hw])]
  simp

/-- (M′, #92 H7-restcrash 2026-12-09, ledger "the lend body") **A rename's two names after a crash, against one kept
set**: the source `bs` of `js` (crash promise `durNamed is` at `n`) and the target `bd` of `jd` (`durNamed i0` at `n`),
both claims logged at the rename's one entry `x` (`os.Rename`'s `renFileOut`: the source deleted, the target the
moved inode `is`). A crash keeping both claims' entries below `n` (`RegionCrashed` over the two claims, one kept set)
either drops `x` (the source still `is`, the target still `i0`) or keeps it (the source gone, the target `is`): the
rename is kept or lost whole. From `RegionCrashed`'s definition only. -/
theorem crashLeaves_ren_pair {hs hd : NamesH} {js jd : Ino} {bs bd : GoString} {is i0 : Ino} {n x : Nat}
    {e : Fs.LogEntry} {cs cd : Ents} {m' : Tree}
    (hs1 : CrashLeaves hs js bs (durNamed is) n) (hd1 : CrashLeaves hd jd bd (durNamed i0) n)
    (hws : e.op.Writes js bs) (hwd : e.op.Writes jd bd)
    (hcs : cs !! bs = none) (hcd : cd !! bd = some (.file is))
    (hr : RegionCrashed [(js, .only [bs], hs.log x e cs), (jd, .only [bd], hd.log x e cd)] n m') :
    (m'.entry js bs = some (.file is) ∧ m'.entry jd bd = some (.file i0)) ∨
      (m'.entry js bs = none ∧ m'.entry jd bd = some (.file is)) := by
  obtain ⟨K, -, hK, hv⟩ := hr
  have m1 : ((js, .only [bs], hs.log x e cs) : Claim) ∈
      [(js, .only [bs], hs.log x e cs), (jd, .only [bd], hd.log x e cd)] := by simp
  have m2 : ((jd, .only [bd], hd.log x e cd) : Claim) ∈
      [(js, .only [bs], hs.log x e cs), (jd, .only [bd], hd.log x e cd)] := by simp
  have v1 := hv _ m1 bs (by simp [NameSet.Mem])
  have v2 := hv _ m2 bd (by simp [NameSet.Mem])
  simp only at v1 v2
  rw [v1, v2]
  by_cases hx : K x
  · right
    rw [valAfter_log_take _ _ _ _ _ _ _ hx hws, valAfter_log_take _ _ _ _ _ _ _ hx hwd]
    exact ⟨hcs, hcd⟩
  · left
    rw [valAfter_log_skip _ _ _ _ _ _ _ hx, valAfter_log_skip _ _ _ _ _ _ _ hx]
    refine ⟨hs1 K (fun xe hxe hlt => hK _ m1 xe.1 xe.2.1 xe.2.2 ?_ hlt),
      hd1 K (fun xe hxe hlt => hK _ m2 xe.1 xe.2.1 xe.2.2 ?_ hlt)⟩
    · simp [NamesH.log, hxe]
    · simp [NamesH.log, hxe]

open Classical in
/-- What a claim's history leaves after a crash depends on the kept entries only among the history's own. -/
theorem valAfter_congrK {h : NamesH} {j : Ino} {K K' : Nat → Prop} (b : GoString)
    (hK : ∀ y e E, (y, e, E) ∈ h.ents → (K y ↔ K' y)) : h.valAfter j K b = h.valAfter j K' b := by
  unfold NamesH.valAfter
  have hf : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) :=
    List.filter_congr (fun xe hxe => by
      obtain ⟨y, e, E⟩ := xe
      exact decide_eq_decide.2 (and_congr_left' (hK y e E hxe)))
  rw [hf]

theorem dirCl_val_congrK {j : Ino} {K K' : Nat → Prop} (c : DirCl)
    (hK : ∀ h ∈ c.hs, ∀ y e E, (y, e, E) ∈ h.ents → (K y ↔ K' y)) (b : GoString) :
    c.val j K b = c.val j K' b := by
  cases c with
  | whole h => exact valAfter_congrK b (hK h (by simp [DirCl.hs]))
  | split x h1 h2 =>
    simp only [DirCl.val]
    split
    · exact valAfter_congrK b (hK h1 (by simp [DirCl.hs]))
    · exact valAfter_congrK b (hK h2 (by simp [DirCl.hs]))

theorem walk_two {m : Tree} {j J : Ino} {a b : GoString} (h : walk m (.dir j) [a, b] = some (.dir J)) :
    ∃ jm, m.entry j a = some (.dir jm) ∧ m.entry jm b = some (.dir J) := by
  simp only [walk] at h
  split at h
  · rename_i n hn
    cases n with
    | dir jm =>
      simp only [walk] at h
      split at h
      · rename_i n2 hn2
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨jm, hn, hn2⟩
      · cases h
    | file _ => simp [walk] at h
  · cases h

/-- ((A), 2026-12-09) **A resolved snapshot directory is `member/snap` under the data directory**: the converse of
`dataBodyCrashAt`'s premise naming it (`lookup_joinPath`, `walk_two`). -/
theorem lookupH_snap_dir {R : Roots} {V : Hist} {dd : GoString} {jd J : Ino} (hR : RootsOk R) (hrd : (dd, jd) ∈ R)
    (h : lookupH R V (joinPath dd [go!"member", go!"snap"]) = some (.dir J)) :
    ∃ jm, V.now.entry jd go!"member" = some (.dir jm) ∧ V.now.entry jm go!"snap" = some (.dir J) := by
  have hok : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold NameOk; decide
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold NameOk; decide
    · cases hx
  unfold lookupH at h
  rw [lookup_joinPath (st := Hist.st R V) hR hrd hok, histSt_tree] at h
  exact walk_two h

/-- (M2) **The backend's crash outcomes** at the record's pair: the durable data, or the pending commit's. -/
theorem bk_out {d : DataAbs} {Dl Dc D' : backend.Data} (h : dataDbTie d Dl Dc) (hD : D' = Dl ∨ D' = Dc) :
    ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db = some D' := by
  obtain ⟨h1, h2⟩ := h
  have kept : D' = Dl → ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db = some D' :=
    fun e => ⟨{ d with pend := none }, .inl rfl, rfl, by rw [e]; exact h1⟩
  rcases hD with e | e
  · exact kept e
  rcases h2 with ⟨-, e2⟩ | hp
  · exact kept (e.trans e2)
  · exact ⟨{ d with db := some Dc, pend := none }, .inr ⟨Dc, hp, rfl⟩, rfl, by rw [e]⟩

/-- (D10) **The payload's tie at the data a crash left** (one of the pair's). -/
theorem tie_out {idx : backend.Data → Nat} {x : Nat} {D0 Dl Dc D' : backend.Data}
    (hw : x ≤ idx Dl ∧ x ≤ idx Dc ∧ (dbLive D0 → dbLive Dl ∧ dbLive Dc)) (hD : D' = Dl ∨ D' = Dc) :
    x ≤ idx D' ∧ (dbLive D0 → dbLive D') := by
  rcases hD with rfl | rfl
  · exact ⟨hw.1, fun h => (hw.2.2 h).1⟩
  · exact ⟨hw.2.1, fun h => (hw.2.2 h).2⟩

open Classical in
/-- (D10) **The abstract `db` at a backend's data**: none for an empty one (a crash outcome at the payload's data). -/
noncomputable def dbAt (D : backend.Data) : Option backend.Data := if D = ∅ then none else some D

theorem dbAt_empty : dbAt ∅ = none := by unfold dbAt; simp

theorem dbAt_of_ne {D : backend.Data} (h : D ≠ ∅) : dbAt D = some D := by unfold dbAt; simp [h]

theorem dbAt_getD (D : backend.Data) : (dbAt D).getD ∅ = D := by
  unfold dbAt; by_cases hz : D = ∅ <;> simp [hz]

/-- (D10) **A pre-birth crash at the payload's backend** `D'` (an open arm, `d` the state at the open, `dataDbTie` at its
pair): the outcome at rest at `D'` (`none` for an empty one) keeps the lifecycle's tie and every phase, `.none` behind
its guard (the payload left a pre-`wal.Create` stage, the client's `KBpre`); a pending phase's live stage is the open's
`Dl`, whose liveness the payload kept (`dataKBTie`). -/
theorem freshTie_pay {C : CoupleCtx} {d d' : DataAbs} {b : DbFresh} {Dl Dc D' : backend.Data}
    (hdbt : dataDbTie d Dl Dc) (hft : freshTie C d b) (hl : dbLive Dl → dbLive D')
    (hdb : d'.db = dbAt D') (hp : d'.pend = none) :
    ∃ b', freshTie C d' b' ∧
      ∀ k, phaseOk C k b → (k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → C.preCreate D) → phaseOk C k b' := by
  have hpend : ∀ md, phaseOk C (.pending md) b → dbLive D' := by
    intro md hk
    obtain ⟨D1, rfl, hD1⟩ := hk
    obtain ⟨-, -, -, hlv⟩ := hft
    exact hl (hlv hD1 Dl (.inl hdbt.1))
  by_cases hz : D' = ∅
  · refine ⟨.absent, ⟨by simp [hdb, hz, dbAt_empty], hp⟩, fun k hk _ => ?_⟩
    cases k with
    | none => trivial
    | unsaved _ => trivial
    | pending md => exact absurd (hpend md hk) (by rw [hz]; exact fun h => dbLive_ne h rfl)
  · have hdb' : d'.db = some D' := by rw [hdb, dbAt_of_ne hz]
    refine ⟨.stage D', ⟨by simp [hdb'], .inl hdb', fun h X hX => ?_, fun h X hX => ?_⟩, fun k hk hg => ?_⟩
    · rcases hX with hX | hX
      · rw [hdb'] at hX; cases hX; exact h
      · rw [hp] at hX; cases hX
    · rcases hX with hX | hX
      · rw [hdb'] at hX; cases hX; exact h
      · rw [hp] at hX; cases hX
    cases k with
    | none =>
      rcases hg with hg | hg
      · exact absurd rfl hg
      · exact hg D' hdb' hz
    | unsaved _ => trivial
    | pending md => exact ⟨D', rfl, hpend md hk⟩

/-- (ps2-f0e) **A crash that loses `db`** (`first_out_gone` without the first start's tie): an outcome at rest whose
`db` reads as `∅`. -/
theorem out_gone {d : DataAbs} (hz : d.db.getD ∅ = ∅ ∨ d.pend = some ∅) :
    ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db.getD ∅ = ∅ := by
  by_cases hpe : d.pend = some ∅
  · exact ⟨{ d with db := some ∅, pend := none }, .inr ⟨∅, hpe, rfl⟩, rfl, rfl⟩
  · exact ⟨{ d with pend := none }, .inl rfl, rfl, hz.resolve_right hpe⟩

/-- (ps2-f0e) **The floor below every crash outcome** of a state tied to the record pair `(Dl, Dc)`. -/
theorem tie_floor {d d' : DataAbs} {x : Nat} {idx : backend.Data → Nat} {Dl Dc : backend.Data}
    (h : dataDbTie d Dl Dc) (hx : x ≤ idx Dl ∧ x ≤ idx Dc) (hc : dataAbsCrash d d') :
    ∀ D, d'.db = some D → x ≤ idx D := by
  intro D hD
  have ho := dataAbsCrash_dbOut hc (.inl hD)
  obtain ⟨h1, h2⟩ := h
  rcases ho with e | e
  · rw [h1] at e; cases e; exact hx.1
  · rcases h2 with ⟨hp, -⟩ | hp
    · rw [hp] at e; cases e
    · rw [hp] at e; cases e; exact hx.2

/-- (H7-d11) A crash keeps a backend: at a tie, the outcome has one. -/
theorem tie_none {d d' : DataAbs} {Dl Dc : backend.Data} (h : dataDbTie d Dl Dc) (hc : dataAbsCrash d d') :
    d'.db ≠ none := by
  intro hn
  rcases hc with rfl | ⟨D, -, rfl⟩
  · simp only at hn; rw [h.1] at hn; cases hn
  · simp at hn

/-- (H7-d11) **`first`'s floor across a crash**: below every backend the crash can leave, and below `∅` without one. -/
theorem first_floor {d d' : DataAbs} {x : Nat} {idx : backend.Data → Nat}
    (hfl : ∀ D, (d.db.getD ∅ = D ∨ d.pend = some D) → x ≤ idx D) (hc : dataAbsCrash d d') :
    (∀ D, d'.db = some D → x ≤ idx D) ∧ (d'.db = none → x ≤ idx ∅) := by
  rcases hc with rfl | ⟨D0, hp, rfl⟩
  · refine ⟨fun D hD => hfl D (.inl (by simp only at hD; rw [hD]; rfl)), fun hn => hfl ∅ (.inl ?_)⟩
    simp only at hn; rw [hn]; rfl
  · refine ⟨fun D hD => ?_, fun hn => by simp at hn⟩
    simp only [Option.some.injEq] at hD; subst hD; exact hfl _ (.inr hp)

theorem floor_out {d' : DataAbs} {x : Nat} {idx : backend.Data → Nat} {Dl Dc D' : backend.Data}
    (hx : x ≤ idx Dl ∧ x ≤ idx Dc) (hD' : D' = Dl ∨ D' = Dc) (hdd : d'.db = some D') :
    ∀ D, d'.db = some D → x ≤ idx D := by
  intro D hD
  rw [hdd] at hD
  cases hD
  rcases hD' with rfl | rfl
  · exact hx.1
  · exact hx.2

/-! ### (D11) A claim's names now, from its history -/

private theorem d11_valAfter_skip (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Fs.Ents) (hn : ¬ (K x ∧ e.op.Writes j b)) :
    (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_neg (by simpa using hn), List.append_nil]

private theorem d11_valAfter_last (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Fs.Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_pos (by simp [hK, hw])]
  simp

/-- (D11, 2026-12-09) **A claim of the history `V`, at a crash keeping every entry, holds its names as `V` has them
now**: `valAfter` at `K = True` is the current entry (the last entry writing the name left it, and no later entry
writes it). What reads a claim's current entries off `dataLeftHA` at `K = True`. -/
theorem namesOf_valAfter_all (V : Hist) (j : Ino) (N : NameSet) (b : GoString) (hb : N.Mem b) :
    (namesOf V j N).valAfter j (fun _ => True) b = V.now.entry j b := by
  obtain ⟨T, log⟩ := V
  suffices H : ∀ r : List Fs.LogEntry,
      (namesOf (T, r.reverse) j N).valAfter j (fun _ => True) b = (Hist.now (T, r.reverse)).entry j b by
    simpa using H log.reverse
  intro r
  induction r with
  | nil =>
    classical
    unfold NamesH.valAfter namesOf
    simp only [List.reverse_nil, List.length_nil, List.range_zero, List.filterMap_nil, List.filter_nil,
      List.getLast?_nil]
    rw [restrictN_lookup _ _ _ hb, entsOf_lookup]
    rfl
  | cons e r ih =>
    rw [List.reverse_cons]
    generalize r.reverse = log at ih
    have hnow : Hist.now (T, log ++ [e]) = e.op.apply (Hist.now (T, log)) := hist_now_snoc (T, log) e
    by_cases hw : ∃ b', N.Mem b' ∧ e.op.Writes j b'
    · have hn : namesOf (T, log ++ [e]) j N = (namesOf (T, log) j N).log log.length e
          (restrictN N (entsOf (e.op.apply (Hist.now (T, log))) j)) := namesOf_snoc_written (T, log) e j N hw
      rw [hn, hnow]
      by_cases hwb : e.op.Writes j b
      · rw [d11_valAfter_last _ _ _ _ _ _ _ trivial hwb, restrictN_lookup _ _ _ hb, entsOf_lookup]
      · rw [d11_valAfter_skip _ _ _ _ _ _ _ (fun h => hwb h.2), ih, apply_other _ _ _ _ hwb]
    · have hn : namesOf (T, log ++ [e]) j N = namesOf (T, log) j N :=
        namesOf_snoc_other (T, log) e j N (fun b' hb' hw' => hw ⟨b', hb', hw'⟩)
      rw [hn, hnow, ih, apply_other _ _ _ _ (fun hw' => hw ⟨b, hb, hw'⟩)]

/-- (D11) **`dataLeftHA` at a crash keeping every entry**: the claims' current `member` is none or `jm`, and then their
current `member/snap` none or `js` (the row's): the claimed histories never leave another directory there. -/
theorem dataLeftHA_all {jd jm js : Ino} {cd cm : DirCl} {hs : NamesH} {n : Nat} {blank : Bool}
    (h : dataLeftHA jd cd (some (jm, cm, some (js, hs))) n blank) :
    cd.val jd (fun _ => True) go!"member" = none ∨ (cd.val jd (fun _ => True) go!"member" = some (.dir jm) ∧
      (cm.val jm (fun _ => True) go!"snap" = none ∨ cm.val jm (fun _ => True) go!"snap" = some (.dir js))) := by
  obtain ⟨-, -, h3⟩ := h (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  rcases h3 with ⟨h, -⟩ | ⟨jm', cm', ss, he, hm, -, -, h5⟩
  · exact .inl h
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine .inr ⟨hm, ?_⟩
    rcases h5 with ⟨h, -⟩ | ⟨js', hs', he', hsn, -⟩
    · exact .inl h
    · simp only [Option.some.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact .inr hsn

end pure

/-! ## Route (A)'s claims of a first start -/

section claimsA
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The halves of a first start's claims, route (A)** (`dataCl` with, on the snapshot directory, only `db`). -/
def dataClA (jd : Ino) (cd : DirCl) : DataSub → List (Claim × DFrac)
  | none => dirClL jd cd
  | some (jm, cm, none) => dirClL jd cd ++ dirClL jm cm
  | some (jm, cm, some (js, hs)) => dirClL jd cd ++ dirClL jm cm ++
      [((js, .only [go!"db"], hs), DFrac.own (1 : Qp).half)]

theorem dataClA_hs (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ((dataClA jd cd ms).map (·.1)).map (·.2.2) = dataHs cd ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;>
    (simp only [dataClA, dataHs, List.map_append, dirClL_hs]; try rfl)

theorem dataClA_claims (L : GooseLocalGS GF) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half cd ∗ dataSubRowA (hG := ⟨G, L⟩) false (1 : Qp).half (1 : Qp).half ms ⊢
      osClaims L (dataClA jd cd ms) := by
  iintro ⟨H1, H2⟩
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · unfold dataClA
    iapply dirClL_claims; iexact H1
  · unfold dataClA dataSubRowA
    iapply (osClaims_append L _ _).2
    isplitl [H1]
    · iapply dirClL_claims; iexact H1
    · iapply dirClL_claims; iexact H2
  · unfold dataClA dataSubRowA
    simp only [ite_false, Bool.false_eq_true]
    icases H2 with ⟨H2, H3⟩
    iapply (osClaims_append L _ _).2
    isplitl [H1 H2]
    · iapply (osClaims_append L _ _).2
      isplitl [H1]
      · iapply dirClL_claims; iexact H1
      · iapply dirClL_claims; iexact H2
    · unfold osClaims
      iapply BigSepL.bigSepL_cons.2
      iframe H3
      iapply BigSepL.bigSepL_nil.2; iempintro

/-- (window, #92 7608694065) **The halves of `first`'s claims at the window flag `w`**: route (A)'s (`dataClA`, the
snapshot directory's claim on `db` only) outside the window; in it (`member/snap` made, its invariant not yet allocated),
the body's half of the snapshot directory's whole claim (`dataCl`), so that the crash reads every name of it. -/
def dataClW (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) : List (Claim × DFrac) :=
  if w then dataCl jd cd ms else dataClA jd cd ms

theorem dataClW_hs (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ((dataClW w jd cd ms).map (·.1)).map (·.2.2) = dataHs cd ms := by
  cases w
  · simp only [dataClW, Bool.false_eq_true, ↓reduceIte]; exact dataClA_hs jd cd ms
  · simp only [dataClW, ↓reduceIte]; exact dataCl_hs jd cd ms

theorem dataClW_claims (L : GooseLocalGS GF) (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half cd ∗ dataSubRowF (hG := ⟨G, L⟩) w ms ⊢
      osClaims L (dataClW w jd cd ms) := by
  cases w
  · simp only [dataClW, dataSubRowF, Bool.false_eq_true, ↓reduceIte]
    exact dataClA_claims L jd cd ms
  · simp only [dataClW, dataSubRowF, ↓reduceIte]
    iintro ⟨H1, %_, H2⟩
    iapply dataCl_claims L jd cd ms
    iframe H1 H2

/-- The data directory's claims are among `dataClW`'s. -/
theorem dataClW_jd (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ∀ x ∈ dirClL jd cd, x ∈ dataClW w jd cd ms := fun x hx => by
  cases w <;> rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClW, dataClA, dataCl, hx]

/-- The member directory's claims are among `dataClW`'s. -/
theorem dataClW_jm (w : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (ss : Option (Ino × NamesH)) :
    ∀ x ∈ dirClL jm cm, x ∈ dataClW w jd cd (some (jm, cm, ss)) := fun x hx => by
  cases w <;> rcases ss with _ | ⟨js, hs⟩ <;> simp [dataClW, dataClA, dataCl, hx]

/-- The snapshot directory's claim at `w` (on `db` only, or whole) is among `dataClW`'s, and names `db`. -/
theorem dataClW_js (w : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    (js, (if w then NameSet.except [] else .only [go!"db"]), hs) ∈
      (dataClW w jd cd (some (jm, cm, some (js, hs)))).map (·.1) := by
  cases w <;> simp [dataClW, dataClA, dataCl]

/-- **The halves of the directories' claims after the backend's move** (`dataSubRowA true`: nothing on the snapshot
directory, whose name `db` `dataDbName` holds). -/
def dataClM (jd : Ino) (cd : DirCl) : DataSub → List (Claim × DFrac)
  | none => dirClL jd cd
  | some (jm, cm, _) => dirClL jd cd ++ dirClL jm cm

theorem dataClM_claims (L : GooseLocalGS GF) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half cd ∗ dataSubRowA (hG := ⟨G, L⟩) true (1 : Qp).half (1 : Qp).half ms ⊢
      osClaims L (dataClM jd cd ms) := by
  iintro ⟨H1, H2⟩
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · unfold dataClM
    iapply dirClL_claims; iexact H1
  · unfold dataClM dataSubRowA
    iapply (osClaims_append L _ _).2
    isplitl [H1]
    · iapply dirClL_claims; iexact H1
    · iapply dirClL_claims; iexact H2
  · unfold dataClM dataSubRowA
    simp only [↓reduceIte]
    icases H2 with ⟨H2, -⟩
    iapply (osClaims_append L _ _).2
    isplitl [H1]
    · iapply dirClL_claims; iexact H1
    · iapply dirClL_claims; iexact H2

end claimsA

/-! ## The pinned handles -/

section handles
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem dataH_sh (c : DataN) (cl : DataCl GF) (g : DataG) : dataH c cl g ⊢ osSharedInv c.R := by
  unfold dataH; iintro ⟨H, -⟩; iexact H

/-- The snapshot directory's handle at its pin, read from the registry (a later credit). -/
theorem dataHB_snap (c : DataN) (cl : DataCl GF) (g : DataG) (γk : GName) :
    ⊢ £ 1 -∗ dataH c cl g -∗ dataPin g.γps γk ={⊤}=∗ snapHandle c cl g γk := by
  iintro Hc #HH #Hpin
  iunfold dataH at HH
  icases HH with ⟨-, #Hreg⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHB at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  iunfold pinSlot at Hps
  icases Hps with (Hn | ⟨%x, #Hpx, #Hsx⟩)
  · iexfalso
    iunfold dataPin at Hpin
    iunfold dataPinNone at Hn
    icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hn with %h
    cases h
  · iunfold dataPin at Hpin Hpx
    icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hpx with %h
    obtain rfl := Option.some.inj h
    imod Hclose $$ [Hpr Hpk] with -
    · inext
      iunfold dataHB
      iframe Hpr Hpk
      iunfold pinSlot
      iright; iexists γk
      iunfold dataPin
      iframe Hpx Hsx
    imodintro; iexact Hsx

/-- The backend's commit invariant at its pin, read from the registry (a later credit). -/
theorem dataHB_bk (c : DataN) (cl : DataCl GF) (g : DataG) (y : GName × Ino × DataO) :
    ⊢ £ 1 -∗ dataH c cl g -∗ dataPinK g.γpk y ={⊤}=∗ bkHandle c cl g y := by
  iintro Hc #HH #Hpin
  iunfold dataH at HH
  icases HH with ⟨-, #Hreg⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHB at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hreg', #Hx⟩ := dataReg_lookup g.γpk (bkHandle c cl g) y $$ [Hpk Hpin]
  · iframe Hpk Hpin
  imod Hclose $$ [Hps Hpr Hreg'] with -
  · inext
    iunfold dataHB
    iframe Hps Hpr Hreg'
  imodintro; iexact Hx

/-- (ps2-f0e) The crash-mode open's record at its pin, read from the registry (a later credit). -/
theorem dataHB_rec (c : DataN) (cl : DataCl GF) (g : DataG) (y : Ino × backend.Data × GName × DataO) :
    ⊢ £ 1 -∗ dataH c cl g -∗ dataPinK g.γpr y ={⊤}=∗ recHandle c cl g y := by
  iintro Hc #HH #Hpin
  iunfold dataH at HH
  icases HH with ⟨-, #Hreg⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHB at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hreg', #Hx⟩ := dataReg_lookup g.γpr (recHandle c cl g) y $$ [Hpr Hpin]
  · iframe Hpr Hpin
  imod Hclose $$ [Hps Hpk Hreg'] with -
  · inext
    iunfold dataHB
    iframe Hps Hpk Hreg'
  imodintro; iexact Hx

end handles

/-! ## The crash law, by sub-state -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (D10) **The fresh carry** from the body's lifecycle half with the outcome's lifecycle clause (`.none` behind its
guard) and the floor at `0`, at a crash outcome. -/
theorem dataCarry_freshP (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) {d' : DataAbs} {b : DbFresh}
    (hk : ∃ b', freshTie cl.C d' b' ∧ ∀ k, phaseOk cl.C k b →
      (k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → cl.C.preCreate D) → phaseOk cl.C k b')
    (x : Nat)
    (hx : ∀ D, d'.db = some D → x ≤ cl.idx D) (hx0 : d'.db = none → x ≤ cl.idx ∅) (hxz : x = 0) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataKBLeft cl d' ∗ dataFresh c.γf (1 : Qp).half b ∗ dataFloorA c x)) ⊢
      dataCarry L' c cl false d' := by
  unfold dataCarry dataFresh
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro ⟨HK, Hf, Hx⟩
  isplitl [Hf HK]
  · isplitl [Hf]
    · iexists b; isplitl [Hf]
      · iexact Hf
      ipureintro; exact hk
    iexact HK
  iexists x; isplitl [Hx]
  · iexact Hx
  ipureintro; exact ⟨hx, hx0, fun _ => hxz⟩

/-- **The fresh carry** from the body's lifecycle half and the floor at `0`, at a crash outcome. -/
theorem dataCarry_fresh (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) {d d' : DataAbs} {b : DbFresh}
    (hc : dataAbsCrash d d') (hft : freshTie cl.C d b) (x : Nat)
    (hx : ∀ D, d'.db = some D → x ≤ cl.idx D) (hx0 : d'.db = none → x ≤ cl.idx ∅) (hxz : x = 0) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataKBLeft cl d' ∗ dataFresh c.γf (1 : Qp).half b ∗ dataFloorA c x)) ⊢
      dataCarry L' c cl false d' := by
  obtain ⟨b', hb', hk⟩ := freshTie_crashK hft hc
  exact dataCarry_freshP L L' c cl ⟨b', hb', fun k h _ => hk k h⟩ x hx hx0 hxz

/-- **The born carry** from the birth certificate and the floor. -/
theorem dataCarry_born (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) {d' : DataAbs} {D : backend.Data}
    (hdb : d'.db = some D) (hlive : dbLive D) (x : Nat) (hx : ∀ D, d'.db = some D → x ≤ cl.idx D) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataBorn c.γf ∗ cl.KBc D D ∗ dataFloorA c x)) ⊢
      dataCarry L' c cl true d' := by
  unfold dataCarry dataBorn
  simp only [↓reduceIte]
  iintro ⟨Hf, HK, Hx⟩
  ihave HK := cl.KBc_0 D D $$ HK
  isplitl [Hf HK]
  · iframe Hf; iexists D; iframe HK; ipureintro; exact ⟨hdb, hlive⟩
  iexists x; isplitl [Hx]
  · iexact Hx
  ipureintro; exact ⟨hx, (fun h => by rw [hdb] at h; cases h), (fun h => by cases h)⟩

/-- (#92 D28 (1) (α)) **The born carry from a carried payload** (`KBc0`: a restart's crash at rest, whose payload no open
took). -/
theorem dataCarry_born0 (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) {d' : DataAbs} {D : backend.Data}
    (hdb : d'.db = some D) (hlive : dbLive D) (x : Nat) (hx : ∀ D, d'.db = some D → x ≤ cl.idx D) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataBorn c.γf ∗ cl.KBc0 D D ∗ dataFloorA c x)) ⊢
      dataCarry L' c cl true d' := by
  unfold dataCarry dataBorn
  simp only [↓reduceIte]
  iintro ⟨Hf, HK, Hx⟩
  isplitl [Hf HK]
  · iframe Hf; iexists D; iframe HK; ipureintro; exact ⟨hdb, hlive⟩
  iexists x; isplitl [Hx]
  · iexact Hx
  ipureintro; exact ⟨hx, (fun h => by rw [hdb] at h; cases h), (fun h => by cases h)⟩

/-- (W1, H7-d11 2026-12-09) **The removal window's crash carry** (`dataCarryWin`) at a crash outcome `d'` of the
window: the outcome with no `db` at `absent`, the one at the backend at the window's stage (`freshTie_crashW`), the
payload at the state before the unlink, the lent half, the floor at `0`. -/
theorem dataCarryWin_of (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) {d d' : DataAbs}
    {b : DbFresh} {D : backend.Data} (hw : dataWinTie cl.C d b D) (hc : dataAbsCrash d d')
    :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataKBLeft cl { d with db := some D, pend := none } ∗ walNoPendH g.γpn ∗
       dataFresh c.γf (1 : Qp).half b ∗ dataFloorA c 0)) ⊢
      dataCarryWin L' c cl g d' := by
  unfold dataCarryWin dataFresh walNoPendH
  iintro ⟨HKL, Hh, Hf, Hx⟩
  obtain ⟨b', hb', hk⟩ := freshTie_crashW hw hc
  isplitl [Hf]
  · iexists b
    isplitl [Hf]
    · iexact Hf
    ipureintro; exact ⟨b', hb', hk⟩
  isplitl [Hh]; · iexact Hh
  isplitl [HKL]
  · rcases winTie_out hw hc with rfl | hn
    · iexact HKL
    · iapply dataKBLeft_gone cl (by rw [hn]; rfl); iapply dataKBLeft_own cl _ $$ HKL
  iexists 0
  isplitl [Hx]
  · iexact Hx
  ipureintro; exact ⟨fun _ _ => Nat.zero_le _, fun _ => Nat.zero_le _, rfl⟩

/-- (W1, H7-d11 2026-12-09) **The comp crash's normalization of a crash in the removal window**: with the WAL store's
lifecycle at `k` not pending (or the generation's pending mark, which the lent half refutes: `walPendG_noPendH`) and
the member's lifecycle half at `b` (`phaseOk C k b`, the member invariant's), both halves move to the window carry's
stage `b'` (`phaseOk C k b'`: the window's clause at a not-pending `k`) and the carry is `dataCarry`'s (at `b'`, whose
clause holds by reflexivity). The lent half is dropped: it is the crashed generation's. -/
theorem dataCarryWin_norm (L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) (d' : DataAbs)
    (k : WalFresh) (b : DbFresh) (hk : phaseOk cl.C k b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
     iprop((⌜∀ md, k ≠ .pending md⌝ ∨ walPendG g.γpn) -∗ dataFresh c.γf (1 : Qp).half b -∗
       dataCarryWin L' c cl g d' ==∗
       ∃ b' : DbFresh, ⌜phaseOk cl.C k b'⌝ ∗ dataFresh c.γf (1 : Qp).half b' ∗ dataCarry L' c cl false d')) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  iintro Hp Hm Hc
  iunfold dataCarryWin at Hc
  icases Hc with ⟨⟨%b0, Hf0, %hw⟩, Hh, HKL, Hx⟩
  obtain ⟨b', hb', himp⟩ := hw
  ihave %hnp : ⌜∀ md, k ≠ .pending md⌝ $$ [Hp Hh]
  · icases Hp with (%h | Hp)
    · ipureintro; exact h
    · iexfalso
      iapply walPendG_noPendH g.γpn
      isplitl [Hp]
      · iexact Hp
      · iexact Hh
  iunfold dataFresh at Hf0 Hm
  icombine Hf0 Hm gives %hb
  obtain ⟨-, hb⟩ := hb
  simp only [Option.some.injEq] at hb
  subst hb
  imod dghostVar_update_halves (some b' : Option DbFresh) c.γf _ _ $$ Hf0 Hm with ⟨Hf0, Hm⟩
  imodintro
  iexists b'
  isplitr; · ipureintro; exact himp k hk hnp
  isplitl [Hm]; · iunfold dataFresh; iexact Hm
  iunfold dataCarry
  isimp only [Bool.false_eq_true, ↓reduceIte]
  isplitl [Hf0 HKL]
  · isplitl [Hf0]
    · iexists b'
      isplitl [Hf0]
      · iunfold dataFresh; iexact Hf0
      ipureintro; exact ⟨b', hb', fun _ h _ => h⟩
    iexact HKL
  icases Hx with ⟨%x, Hx, %hxf⟩
  iexists x
  isplitl [Hx]; · iexact Hx
  ipureintro; exact ⟨hxf.1, hxf.2.1, fun _ => hxf.2.2⟩

/-- (W1, H7-d11 2026-12-09) **`first`'s crash carry** at a crash outcome `d'`, from the body's lifecycle (at rest:
`dataCarry`, as `dataCarry_fresh`; in the removal window: `dataCarryWin_of`), the floor at `0` (the not-born floor,
(iii)); `dataCarryAt … .first` unfolded. -/
theorem dataCarry_first (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) {d d' : DataAbs}
    {b : DbFresh} {Dd : backend.Data} (hc : dataAbsCrash d d') (hft : dataFirstTie d Dd)
    (x : Nat) (hxz : x = 0) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataFirstLife cl g d b ∗ dataFresh c.γf (1 : Qp).half b ∗ dataFloorA c x)) ⊢
      iprop(dataCarry L' c cl false d' ∨ (⌜false = false⌝ ∗ dataCarryWin L' c cl g d')) := by
  subst hxz
  unfold dataFirstLife
  iintro ⟨Hl, Hf, Hx⟩
  icases Hl with (⟨%hfrt, HKL, -⟩ | ⟨%D, %hw, HKL, Hh⟩)
  -- (C6) the crash carries the leftover (`KBc_0`), the generation's mark dropped
  all_goals ihave HKL := dataKBLeftU_left (hG := ⟨G, atCtxD L⟩) cl g _ $$ HKL
  · ileft
    iapply dataCarry_fresh L L' c cl hc hfrt 0 (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _) rfl
    isplitl [HKL]; · iapply dataKBLeft_out cl (first_db_out (firstTie_of_fresh hft hfrt) hc) $$ HKL
    iframe Hf Hx
  · iright
    isplitr; · ipureintro; rfl
    iapply dataCarryWin_of L L' c cl g hw hc
    iframe HKL Hh Hf Hx

/-- (D11, 2026-12-09) **The crash keeps the snapshot directory, once** (`snapDir_crashRaw_at`'s premise, in place of
`snapDirKept`): a path of the old generation to `sd` names the directory the crashed tree `V'` names, the path given
back. -/
def dataKeptW (L : GooseLocalGS GF) (c : DataN) (V' : Hist) : IProp GF :=
  iprop(∀ (dq : DFrac) (j : Ino), osPathS (L := atCtxD L) c.R (config.snapDirOf c.dd) dq j ={⊤ \ ↑snapDirN}=∗
    ⌜lookupH c.R V' (config.snapDirOf c.dd) = some (.dir j)⌝ ∗ osPathS (L := atCtxD L) c.R (config.snapDirOf c.dd) dq j)

/-- `snapDirKept` gives the one-shot form (past the backend's move). -/
theorem dataKeptW_of_kept (L : GooseLocalGS GF) (c : DataN) (V' : Hist) (nec : FsNoErrAll) :
    ⊢ snapCrash.snapDirKept (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd) -∗ dataKeptW L c V' := by
  have hcx := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  unfold snapCrash.snapDirKept
  rw [backend.onFs_some hcx]
  iintro #Hk
  iunfold dataKeptW
  iintro %dq %j Hp
  iunfold snapCrash.snapDirKeptF at Hk
  ihave %h := Hk $$ Hp
  imodintro
  iframe Hp
  ipureintro; exact h

/-- (D11) **A claim list's entries now**: every claimed name holds, in the shared history `V`, what its history holds
after every entry (`namesOf_valAfter_all`). -/
theorem osClaims_valAll (L : GooseLocalGS GF) {V : Hist} {Γn : GMap (Ino × NameSet) NamesH} (hcoh : NamesCoh V Γn) :
    ∀ cl : List (Claim × DFrac), ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗ osClaims L cl -∗
      ⌜∀ cc ∈ cl.map (·.1), ∀ b, cc.2.1.Mem b → V.now.entry cc.1 b = cc.2.2.valAfter cc.1 (fun _ => True) b⌝
  | [] => by
    iintro _ _
    ipureintro
    intro cc hc
    simp at hc
  | x :: cl => by
    iintro HA H
    icases (osClaims_cons L x cl).1 $$ H with ⟨Hx, H⟩
    icases osNames_auth L hcoh _ _ _ _ $$ HA Hx with %hx
    icases osClaims_valAll L hcoh cl $$ HA H with %hr
    ipureintro
    intro cc hc b hb
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [hx, namesOf_valAfter_all _ _ _ _ hb]
    · exact hr cc hc b hb

/-- (D11, 2026-12-09) **The one-shot keep from a first start's claims** (`.first`/`.opened`, before the backend's
move, where the body holds no durable spine): the claims on the data directory `jd` and the member directory `jm`
(any fraction, here the halves `crashRest_region'` gives back), with `dataLeftHA` read at every entry kept
(`dataLeftHA_all`: now `member` is none or `jm`, `member/snap` none or `js`), and the crashed tree naming `js` at
`sd`: a path of the old generation to `sd` resolves, in the shared history now, through `jd/member/snap`, so to
`js` (`osPathS_lookup`, `osClaims_valAll`). -/
theorem dataKeptOnce (L : GooseLocalGS GF) (c : DataN) (V' : Hist) (jd jm js : Ino) (cd cm : DirCl)
    (cl : List (Claim × DFrac)) (hsub : ∀ x ∈ dirClL jd cd ++ dirClL jm cm, x ∈ cl)
    (hrd : (c.dd, jd) ∈ c.R) (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hm : cd.val jd (fun _ => True) go!"member" = none ∨ (cd.val jd (fun _ => True) go!"member" = some (.dir jm) ∧
      (cm.val jm (fun _ => True) go!"snap" = none ∨ cm.val jm (fun _ => True) go!"snap" = some (.dir js))))
    (hlkJ : lookupH c.R V' (config.snapDirOf c.dd) = some (.dir js)) :
    ⊢ osSharedInv (L := atCtxD L) c.R -∗ osClaims (atCtxD L) cl -∗ dataKeptW L c V' := by
  iintro #Hsi Hcl
  iunfold dataKeptW
  iintro %dq %j Hp
  unfold osSharedInv
  imod inv_acc snapCrash.osShN_snapDirN $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  obtain ⟨hRok, hcoh⟩ := hcoh
  icases osPathS_lookup (L := atCtxD L) (st := Hist.st c.R Vs) (R := c.R) rfl hcoh
    (config.snapDirOf c.dd) dq j $$ HAn Hp with %hl
  icases osClaims_valAll (atCtxD L) hcoh cl $$ HAn Hcl with %hv
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists Vs, Γn; iframe; ipureintro; exact ⟨hRok, hcoh⟩
  imodintro
  iframe Hp
  ipureintro
  have hok : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold NameOk; decide
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold NameOk; decide
    · cases hx
  rw [hsd, lookup_joinPath (st := Hist.st c.R Vs) hRok.1 hrd hok] at hl
  obtain ⟨jm', h1, h2⟩ := walk_two hl
  rw [histSt_tree] at h1 h2
  have eD : ∀ b, Vs.now.entry jd b = cd.val jd (fun _ => True) b :=
    dirClL_val Vs.now.entry jd cd _ cl (fun x hx => hsub x (List.mem_append_left _ hx)) hv
  have eM : ∀ b, Vs.now.entry jm b = cm.val jm (fun _ => True) b :=
    dirClL_val Vs.now.entry jm cm _ cl (fun x hx => hsub x (List.mem_append_right _ hx)) hv
  rw [eD] at h1
  rcases hm with hm | ⟨hm, hs⟩
  · rw [hm] at h1; cases h1
  rw [hm] at h1
  cases h1
  rw [eM] at h2
  rcases hs with hs | hs
  · rw [hs] at h2; cases h2
  rw [hs] at h2
  cases h2
  exact hlkJ

/-! ### What the take left, at the crash (#92 d4 M′ C3, ledger "#92 d4 M′ C2/C3", change 5)

The snapshot directory's removal facts (`dataRmG`: the counter past `i`, or the generation's take mark at `i`) weakened
to the counter alone at the crash, from the floor's take state: none made (the floor's half of the take token refutes
every mark), lent (the mark's index revived from the lend record, `ko`), done (the counter past the mark's index), or
committed (`ren j`: the rename kept raises the counter; lost, the source revived). -/

theorem w64_eq_of_nat {i j : w64} (h : uint.nat i = uint.nat j) : i = j := by
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat] at h ⊢
  omega

/-- **The removal facts' one-shot weakening at the crash** (`snapDir_crashRaw_at`'s `HW`), away from the revived index. -/
def dataRmW (L : GooseLocalGS GF) (c : DataN) (g : DataG) (ko : Option (w64 × backend.Data)) : IProp GF :=
  iprop(∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → dataRmG (hG := ⟨G, atCtxD L⟩) c g i) -∗
    □ (∀ i, ⌜S i ∧ snapCrash.kidx ko ≠ some i⌝ → monoNatLbOwn (GF := GF) c.γrm (uint.nat i + 1)))

/-- No take made: the floor's half of the take token refutes every revival mark; the registry, with nothing in flight,
gives every live mark the counter past it. -/
theorem dataRmW_free (L : GooseLocalGS GF) (c : DataN) (g : DataG) (x0 n : Nat) :
    ⊢ dataTakeFree (GF := GF) g x0 -∗ dataLiveReg g n none -∗ monoNatLbOwn c.γrm n -∗ dataRmW L c g none := by
  iintro HU Hreg #Hlbn
  unfold dataRmW
  iintro %S #HA %i
  by_cases hS : S i
  · ihave #Hi := HA $$ %i %hS
    iunfold dataRmG at Hi
    icases Hi with ⟨-, (#Hlb | ⟨%Js, %Dm, #Hm⟩ | #Hl)⟩
    · iintro !> -; iexact Hlb
    · unfold dataTakeMark dataTakeFree
      icases Hm with ⟨%x1, Hm⟩
      icases dghostVar_agree g.γtk _ _ _ _ $$ Hm HU with %hag
      simp at hag
    · icases dataLiveReg_mark g n none i $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · cases hr
      iintro !> -
      iapply monoNatLbOwn_le (γ := c.γrm) (uint.nat i + 1) hr $$ Hlbn
  · iintro !> %h
    exact absurd h.1 hS

/-- The take made at `j`, its index revived (lent, or the rename lost): every other mark disagrees; the registry, with
nothing in flight, gives every live mark the counter past it. -/
theorem dataRmW_mark (L : GooseLocalGS GF) (c : DataN) (g : DataG) (j : w64) (Js : Ino) (D Dm : backend.Data) (n : Nat) :
    ⊢ dataTakeMark (GF := GF) g j Js Dm -∗ dataLiveReg g n none -∗ monoNatLbOwn c.γrm n -∗
      dataRmW L c g (some (j, D)) := by
  iintro #Hm Hreg #Hlbn
  unfold dataRmW
  iintro %S #HA %i
  by_cases hS : S i
  · ihave #Hi := HA $$ %i %hS
    iunfold dataRmG at Hi
    icases Hi with ⟨-, (#Hlb | ⟨%Js', %Dm', #Hm'⟩ | #Hl)⟩
    · iintro !> -; iexact Hlb
    · icases dataTakeMark_agree g i j Js' Js Dm' Dm $$ [] with %hag
      · iframe Hm Hm'
      iintro !> %hi
      exfalso
      apply hi.2
      simp [snapCrash.kidx, w64_eq_of_nat hag.1]
    · icases dataLiveReg_mark g n none i $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · cases hr
      iintro !> -
      iapply monoNatLbOwn_le (γ := c.γrm) (uint.nat i + 1) hr $$ Hlbn
  · iintro !> %h
    exact absurd h.1 hS

/-- The take made at `j` and the counter past it (done, or the rename kept): every revival mark is at `j`; the
registry, with nothing in flight, gives every live mark the counter past it. -/
theorem dataRmW_done (L : GooseLocalGS GF) (c : DataN) (g : DataG) (j : w64) (Js : Ino) (Dm : backend.Data) (n : Nat) :
    ⊢ dataTakeMark (GF := GF) g j Js Dm -∗ dataLiveReg g n none -∗ monoNatLbOwn c.γrm n -∗
      monoNatLbOwn (GF := GF) c.γrm (uint.nat j + 1) -∗ dataRmW L c g none := by
  iintro #Hm Hreg #Hlbn #Hlbj
  unfold dataRmW
  iintro %S #HA %i
  by_cases hS : S i
  · ihave #Hi := HA $$ %i %hS
    iunfold dataRmG at Hi
    icases Hi with ⟨-, (#Hlb | ⟨%Js', %Dm', #Hm'⟩ | #Hl)⟩
    · iintro !> -; iexact Hlb
    · icases dataTakeMark_agree g i j Js' Js Dm' Dm $$ [] with %hag
      · iframe Hm Hm'
      iintro !> -
      rw [w64_eq_of_nat hag.1]
      iexact Hlbj
    · icases dataLiveReg_mark g n none i $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · cases hr
      iintro !> -
      iapply monoNatLbOwn_le (γ := c.γrm) (uint.nat i + 1) hr $$ Hlbn
  · iintro !> %h
    exact absurd h.1 hS

/-- (liveinst T1, D-T1.4′, 2026-12-10) **A live take of `j` in flight**: its token half refutes every revival mark; the
registry gives every other live mark the counter past it; `j` itself is the revived index, or the counter is past it
(the rename kept). -/
theorem dataRmW_live (L : GooseLocalGS GF) (c : DataN) (g : DataG) (x0 n : Nat) (j : w64) (Dj : backend.Data)
    (ko : Option (w64 × backend.Data)) :
    ⊢ dataTakeLive (GF := GF) g x0 j Dj -∗ dataLiveReg g n (some j) -∗ monoNatLbOwn c.γrm n -∗
      (⌜snapCrash.kidx ko = some j⌝ ∨ monoNatLbOwn c.γrm (uint.nat j + 1)) -∗ dataRmW L c g ko := by
  iintro HU Hreg #Hlbn #Hk
  unfold dataRmW
  iintro %S #HA %i
  by_cases hS : S i
  · ihave #Hi := HA $$ %i %hS
    iunfold dataRmG at Hi
    icases Hi with ⟨-, (#Hlb | ⟨%Js, %Dm, #Hm⟩ | #Hl)⟩
    · iintro !> -; iexact Hlb
    · unfold dataTakeMark dataTakeLive
      icases Hm with ⟨%x1, Hm⟩
      icases dghostVar_agree g.γtk _ _ _ _ $$ Hm HU with %hag
      simp at hag
    · icases dataLiveReg_mark g n (some j) i $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · have hji : j = i := Option.some.inj hr
        subst hji
        iintro !> %hi
        icases Hk with (%hk | #Hlbj)
        · exfalso; exact hi.2 hk
        · iexact Hlbj
      iintro !> -
      iapply monoNatLbOwn_le (γ := c.γrm) (uint.nat i + 1) hr $$ Hlbn
  · iintro !> %h
    exact absurd h.1 hS

/-- (Option U, 2026-12-11) **A revival take of `j`** (the floor's half of its ticket): a revival mark (none is minted
any more) agrees with it, so is at `j`; the registry gives every live mark but `j` the counter past it; `j` itself is
the revived index, or the counter is past it (done, or the rename kept). -/
theorem dataRmW_rev (L : GooseLocalGS GF) (c : DataN) (g : DataG) (x0 n : Nat) (j : w64) (Js : Ino)
    (Dj : backend.Data) (lo : Option w64) (ko : Option (w64 × backend.Data)) (hlo : lo = none ∨ lo = some j) :
    ⊢ dataTakeRev (GF := GF) g x0 j Js Dj -∗ dataLiveReg g n lo -∗ monoNatLbOwn c.γrm n -∗
      (⌜snapCrash.kidx ko = some j⌝ ∨ monoNatLbOwn c.γrm (uint.nat j + 1)) -∗ dataRmW L c g ko := by
  iintro HU Hreg #Hlbn #Hk
  unfold dataRmW
  iintro %S #HA %i
  by_cases hS : S i
  · ihave #Hi := HA $$ %i %hS
    iunfold dataRmG at Hi
    icases Hi with ⟨-, (#Hlb | ⟨%Js', %Dm, #Hm⟩ | #Hl)⟩
    · iintro !> -; iexact Hlb
    · unfold dataTakeMark dataTakeRev
      icases Hm with ⟨%x1, Hm⟩
      icases dghostVar_agree g.γtk _ _ _ _ $$ Hm HU with %hag
      simp only [Prod.mk.injEq, Option.some.injEq] at hag
      have hji : i = j := w64_eq_of_nat hag.1.1
      subst hji
      iintro !> %hi
      icases Hk with (%hk | #Hlbj)
      · exfalso; exact hi.2 hk
      · iexact Hlbj
    · icases dataLiveReg_mark g n lo i $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · have hji : j = i := by
          rcases hlo with h | h
          · rw [h] at hr; cases hr
          · rw [h] at hr; exact Option.some.inj hr
        subst hji
        iintro !> %hi
        icases Hk with (%hk | #Hlbj)
        · exfalso; exact hi.2 hk
        · iexact Hlbj
      iintro !> -
      iapply monoNatLbOwn_le (γ := c.γrm) (uint.nat i + 1) hr $$ Hlbn
  · iintro !> %h
    exact absurd h.1 hS

/-- **The floor at a crash, with what the take left for the snapshot directory**: the strict floor, and either a
revival kit with the removal facts' weakening (no take, lent: the lend record's file, whose name the crash keeps, or
done; liveinst T1: a live take in flight, lent, as the lent revival), or the committed record `Rc` with its mark, the
live-take registry and the counter's lower bound (for `ren j` to weaken the removal facts once it knows kept or lost). -/
theorem dataFloor_crashK (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataN) (cl : DataCl GF) (g : DataG) (x : Nat) (Rc : w64 → Ino → IProp GF) :
    ⊢ osSharedInv (L := atCtxD L) c.R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
      dataFloorT (hG := ⟨G, atCtxD L⟩) c cl g x Rc ={⊤}=∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ∗ dataFloorA (GF := GF) c x ∗
      ((∃ ko : Option (w64 × backend.Data),
          snapCrash.reviveG (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) V'
            (dataImgG c cl g) ko ∗ dataRmW L c g ko) ∨
        ∃ (x0 : Nat) (j : w64) (Js : Ino) (Dj : backend.Data) (n : Nat), dataTakeRev (GF := GF) g x0 j Js Dj ∗
          Rc j Js ∗ dataLiveReg g n (some j) ∗ monoNatLbOwn c.γrm n) := by
  iintro #Hsi Hr Hfl
  unfold dataFloorT
  icases Hfl with ⟨Hx, %n, Hn, %hn, Hor⟩
  ihave #Hlbn := monoNatLbOwn_get c.γrm 1 n $$ Hn
  icases Hor with (⟨%x0, Hb, -, Hreg⟩ | ⟨%x0, %j, %Js, %Dj, Hm, Hk⟩ | ⟨%x0, %j, %Js, %Dj, Hlv, -, Hreg, Hl⟩)
  · imodintro
    iframe Hr
    isplitl [Hx Hn]
    · unfold dataFloorA; iframe Hx; iexists n; iframe Hn; ipureintro; exact hn
    ileft
    iexists none
    isplitr
    · unfold snapCrash.reviveG; iempintro
    iapply dataRmW_free L c g x0 n $$ Hb Hreg Hlbn
  rotate_left
  · -- a live take in flight, lent: the lend record's name read across the crash, as the lent revival's
    iunfold dataLend at Hl
    icases Hl with ⟨-, %b, %h, %i, %hp, #Hp, Hnl, #Hnc, Hfh, #Himg⟩
    obtain ⟨hpe, hb, -⟩ := hp
    have hbj : b = snap.snapDBName j := by
      rw [bootSnap.snapDBPath_child] at hpe
      exact (snapCrash.child_inj (snap.snapDBName_nameOk j) hb hpe).2.symm
    subst hbj
    imod nameCrash_crash Q (atCtxD L) (atCtxD L') Dx tt V' c.R Js (snap.snapDBName j) (DFrac.own (1 : Qp).half) h
      (durNamed i) ⊤ (by simp) $$ Hsi Hr Hnl Hnc with ⟨%hv, Hr, Hnl⟩
    unfold durNamed at hv
    imodintro
    iframe Hr
    isplitl [Hx Hn]
    · unfold dataFloorA; iframe Hx; iexists n; iframe Hn; ipureintro; exact hn
    ileft
    iexists some (j, Dj)
    isplitl [Hnl Hfh]
    · unfold snapCrash.reviveG
      iexists Js, DFrac.discard, h, i
      iframe Hp Hnl Hfh Himg
      ipureintro; exact hv
    iapply dataRmW_live L c g x0 n j Dj (some (j, Dj)) $$ Hlv Hreg Hlbn
    ileft; ipureintro; simp [snapCrash.kidx]
  icases Hk with (⟨Hreg, (Hl | Hrc)⟩ | ⟨Hreg, %hj⟩)
  · -- lent: the lend record's name read across the crash
    iunfold dataLend at Hl
    icases Hl with ⟨-, %b, %h, %i, %hp, #Hp, Hnl, #Hnc, Hfh, #Himg⟩
    obtain ⟨hpe, hb, -⟩ := hp
    have hbj : b = snap.snapDBName j := by
      rw [bootSnap.snapDBPath_child] at hpe
      exact (snapCrash.child_inj (snap.snapDBName_nameOk j) hb hpe).2.symm
    subst hbj
    imod nameCrash_crash Q (atCtxD L) (atCtxD L') Dx tt V' c.R Js (snap.snapDBName j) (DFrac.own (1 : Qp).half) h
      (durNamed i) ⊤ (by simp) $$ Hsi Hr Hnl Hnc with ⟨%hv, Hr, Hnl⟩
    unfold durNamed at hv
    imodintro
    iframe Hr
    isplitl [Hx Hn]
    · unfold dataFloorA; iframe Hx; iexists n; iframe Hn; ipureintro; exact hn
    ileft
    iexists some (j, Dj)
    isplitl [Hnl Hfh]
    · unfold snapCrash.reviveG
      iexists Js, DFrac.discard, h, i
      iframe Hp Hnl Hfh Himg
      ipureintro; exact hv
    iapply dataRmW_rev L c g x0 n j Js Dj (some j) (some (j, Dj)) (.inr rfl) $$ Hm Hreg Hlbn
    ileft; ipureintro; simp [snapCrash.kidx]
  · imodintro
    iframe Hr
    isplitl [Hx Hn]
    · unfold dataFloorA; iframe Hx; iexists n; iframe Hn; ipureintro; exact hn
    iright
    iexists x0, j, Js, Dj, n
    isplitl [Hm]; · iexact Hm
    isplitl [Hrc]; · iexact Hrc
    isplitl [Hreg]; · iexact Hreg
    iexact Hlbn
  · -- done: the counter past the take's index
    ihave #Hlbj := monoNatLbOwn_le (γ := c.γrm) (uint.nat j + 1) hj $$ Hlbn
    imodintro
    iframe Hr
    isplitl [Hx Hn]
    · unfold dataFloorA; iframe Hx; iexists n; iframe Hn; ipureintro; exact hn
    ileft
    iexists none
    isplitr
    · unfold snapCrash.reviveG; iempintro
    iapply dataRmW_rev L c g x0 n j Js Dj none none (.inl rfl) $$ Hm Hreg Hlbn
    iright; iexact Hlbj

/-- **The lent rename's two names across the crash, one region** (`crashLeaves_ren_pair`): the committed record's half
claim on the source `<j>.snap.db` (its history logging the rename's entry) and `db`'s (the same entry), read against
one kept set, keep or lose the rename whole: lost, the source names `is` again and `db` the old file; kept, the source
is gone and `db` names `is`. The source's half claim, path and certificate are given back (the revival's kit). -/
theorem dataRen_pairCrash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataN) (cl : DataCl GF) (g : DataG) (jr : w64) (is i0 : Ino) (Ds : backend.Data) (xr : Nat)
    (er : Fs.LogEntry) (j : w64) (Js J : Ino) (h0 : NamesH) (cd : Ents)
    (hcd : cd !! go!"db" = some (.file is)) (hwd : er.op.Writes J go!"db") :
    ⊢ osSharedInv (L := atCtxD L) c.R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
      dataRenRec (hG := ⟨G, atCtxD L⟩) c cl g jr is Ds xr er j Js -∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) (h0.log xr er cd) -∗
      nameCrash (hG := ⟨G, atCtxD L⟩) h0 J go!"db" (durNamed i0) ={⊤}=∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ∗
      ⌜j = jr ∧ uint.nat j ≤ cl.idx Ds⌝ ∗
      ⌜(V'.now.entry Js (snap.snapDBName j) = some (.file is) ∧ V'.now.entry J go!"db" = some (.file i0)) ∨
        (V'.now.entry Js (snap.snapDBName j) = none ∧ V'.now.entry J go!"db" = some (.file is))⌝ ∗
      (∃ hs : NamesH, osPathS (L := atCtxD L) c.R (config.snapDirOf c.dd) DFrac.discard Js ∗
        osNames (L := atCtxD L) Js (.only [snap.snapDBName j]) (DFrac.own (1 : Qp).half) hs) ∗
      □ dataImgG c cl g j Ds := by
  iintro #Hsi Hr Hrec Hnd #Hnc0
  iunfold dataRenRec at Hrec
  icases Hrec with ⟨-, %hjr, %b, %hs, %hp, #Hp, Hns, #Hncs, #Himg⟩
  obtain ⟨hpe, hb, -, hws⟩ := hp
  have hbj : b = snap.snapDBName j := by
    rw [bootSnap.snapDBPath_child] at hpe
    exact (snapCrash.child_inj (snap.snapDBName_nameOk j) hb hpe).2.symm
  subst hbj
  unfold nameCrash
  icases Hncs with ⟨%n1, #Hlb1, %hc1⟩
  icases Hnc0 with ⟨%n2, #Hlb2, %hc2⟩
  have hmono : ∀ {h : NamesH} {jj : Ino} {bb : GoString} {P : Option Node → Prop} {n n' : Nat}, n ≤ n' →
      CrashLeaves h jj bb P n → CrashLeaves h jj bb P n' :=
    fun hle hc K hK => hc K (fun xe hxe hlt => hK xe hxe (Nat.lt_of_lt_of_le hlt hle))
  ihave #Hlb : osCommitLb (L := atCtxD L) (max n1 n2) $$ []
  · by_cases hle : n1 ≤ n2
    · rw [Nat.max_eq_right hle]; iexact Hlb2
    · rw [Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hle))]; iexact Hlb1
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dx tt V' c.R
      [((Js, .only [snap.snapDBName j], hs.log xr er (GMap.delete (snap.snapDBName j) hs.cur)),
          DFrac.own (1 : Qp).half),
        ((J, .only [go!"db"], h0.log xr er cd), DFrac.own (1 : Qp).half)] (max n1 n2) ⊤ (by simp)
      $$ Hsi Hr [Hns Hnd] Hlb with ⟨%hrc, Hr, Hcl⟩
  · unfold osClaims
    iapply BigSepL.bigSepL_cons.2
    iframe Hns
    iapply BigSepL.bigSepL_singleton.2
    iexact Hnd
  unfold osClaims
  icases BigSepL.bigSepL_cons.1 $$ Hcl with ⟨Hns, -⟩
  simp only [List.map_cons, List.map_nil] at hrc
  have hpair := crashLeaves_ren_pair (hmono (Nat.le_max_left _ _) hc1) (hmono (Nat.le_max_right _ _) hc2) hws hwd
    (GMap.lookup_delete _ _) hcd hrc
  imodintro
  iframe Hr Himg
  isplitr; · ipureintro; exact hjr
  isplitr; · ipureintro; exact hpair
  iexists _
  iframe Hp Hns

/-- **The snapshot directory's crash from the pinned handle** (`snapDir_crash_law_holds`): the body's pin (`dataSnapsB`
once made: the pin and the token) gives the invariant's keep; the crash gives it at the new generation, at the client's
certificates (D26 (b) D5, 2026-12-11: `cl.imgC`, the registry `γs` deleted). -/
theorem dataSnap_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataN) (cl : DataCl GF) (g : DataG) (js : Ino)
    (ko : Option (w64 × backend.Data)) (nec : FsNoErrAll)
    (hV2 : V'.2 = []) (hlkJ : lookupH c.R V' (config.snapDirOf c.dd) = some (.dir js))
    (hDs : ∀ x ∈ Dx, ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ Dx, V'.now.entry js go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataKeptW L c V' -∗
      dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗ dataSnapsB (hG := ⟨G, atCtxD L⟩) c g true -∗
      snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' -∗
      ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' i) -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
      snapCrash.reviveG (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) V'
        (dataImgG c cl g) ko -∗
      dataRmW L c g ko ={⊤}=∗
      ∃ D4 : List Ino, snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd
          cl.imgC (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)) ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V' := by
  have hcx := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hc1 Hc2 #Hcr Hkept #HH Hsnaps Hraw Hslots Hr Hkit HW
  isimp only [dataSnapsB, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hpin, Htok⟩
  imod dataHB_snap (hG := ⟨G, atCtxD L⟩) c cl g γk $$ Hc1 HH Hpin with #Hsh
  ihave Hkeep : iprop(snapDirKeep (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γd
      (dataImgG c cl g) (dataRmG (hG := ⟨G, atCtxD L⟩) c g)) $$ [Htok]
  · iunfold snapHandle at Hsh
    icases Hsh with ⟨%γl, %γh, #Hinv⟩
    iunfold snapDirKeep
    iexists γk, γl, γh
    iframe Hinv Htok
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  iunfold dataKeptW at Hkept
  iunfold dataRmW at HW
  imod snapCrash.snapDir_crashRaw_at (nec := nec) Q (atCtxD L) (atCtxD L') Dx tt V' hV2 c.R js
      (config.snapDirOf c.dd) c.γd (dataImgG c cl g) cl.imgC
      (dataRmG (hG := ⟨G, atCtxD L⟩) c g) (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)) ko hlkJ hDs hDt
      $$ Hc2 Hkeep Hcr HW [] Hkept Hsi Hr Hraw Hslots Hkit with ⟨%D4, Hkeep', Hr⟩
  · iintro !> %j %Dt H; iunfold dataImgG at H; iexact H
  imodintro
  iexists D4
  iframe Hkeep' Hr

/-- (D6, d26b 2026-12-11; (a′) H7-d11 2026-12-09's `dataRaw_splitUnborn` before) **A not-born raw directory keeps its
files and its authority**: the unborn mark refutes every removal fact (`walBornG_unborn`: no `ReleaseSnapDBs` before
the birth), so every saved index has its file (`snapCrash.snapDirRaw_refuteRm`); the images stay (bare `cl.imgC`: a
peer's snapshot saved before the birth is certified). -/
theorem dataRaw_unbornRm (L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) :
    ⊢ walUnbornG (GF := GF) g.γbn -∗
      snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd
        (dataImgG c cl g) (dataRmG (hG := ⟨G, atCtxD L'⟩) c g) -∗
      snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd cl.imgC
        (fun _ : w64 => iprop(False)) ∗ walUnbornG (GF := GF) g.γbn := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  rw [show dataImgG c cl g = cl.imgC from rfl]
  iintro HU Hraw
  iapply snapCrash.snapDirRaw_refuteRm c.R (config.snapDirOf c.dd) c.γd cl.imgC (dataRmG c g)
    (walUnbornG g.γbn) $$ [] HU Hraw
  iintro !> %i HU Hi
  iunfold dataRmG at Hi
  icases Hi with ⟨#Hb, -⟩
  iapply walBornG_unborn g.γbn $$ [HU]
  iframe Hb HU

/-- ((a′); D6, d26b 2026-12-11) **`dataSnap_crash` before the birth**: the directory's crash at the bare images, then
its removal facts refuted by the unborn mark (`dataRaw_unbornRm`); the idle keeps the raw directory with its files and
the snapshot map's authority. -/
theorem dataSnap_crashU (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataN) (cl : DataCl GF) (g : DataG) (js : Ino) (nec : FsNoErrAll)
    (hV2 : V'.2 = []) (hlkJ : lookupH c.R V' (config.snapDirOf c.dd) = some (.dir js))
    (hDs : ∀ x ∈ Dx, ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ Dx, V'.now.entry js go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataKeptW L c V' -∗
      dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗ dataSnapsB (hG := ⟨G, atCtxD L⟩) c g true -∗
      snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' -∗
      ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' i) -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
      walUnbornG (GF := GF) g.γbn ={⊤}=∗
      ∃ D4 : List Ino, snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd cl.imgC
          (fun _ : w64 => iprop(False)) ∗ walUnbornG (GF := GF) g.γbn ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V' := by
  have hcx := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hc1 Hc2 #Hcr Hkept #HH Hsnaps Hraw Hslots Hr HU
  isimp only [dataSnapsB, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hpin, Htok⟩
  imod dataHB_snap (hG := ⟨G, atCtxD L⟩) c cl g γk $$ Hc1 HH Hpin with #Hsh
  ihave Hkeep : iprop(snapDirKeep (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γd
      (dataImgG c cl g) (dataRmG (hG := ⟨G, atCtxD L⟩) c g)) $$ [Htok]
  · iunfold snapHandle at Hsh
    icases Hsh with ⟨%γl, %γh, #Hinv⟩
    iunfold snapDirKeep
    iexists γk, γl, γh
    iframe Hinv Htok
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  iunfold dataKeptW at Hkept
  imod snapCrash.snapDir_crashRaw_at (nec := nec) Q (atCtxD L) (atCtxD L') Dx tt V' hV2 c.R js
      (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataImgG c cl g)
      (dataRmG (hG := ⟨G, atCtxD L⟩) c g) (dataRmG (hG := ⟨G, atCtxD L'⟩) c g) none hlkJ hDs hDt
      $$ Hc2 Hkeep Hcr [] [] Hkept Hsi Hr Hraw Hslots [] with ⟨%D4, Hkeep', Hr⟩
  · iintro %S #HA !> %j %hj
    unfold dataRmG
    iapply HA $$ %j %hj.1
  · iintro !> %j %Dt H; unfold dataImgG; iexact H
  · unfold snapCrash.reviveG; iempintro
  icases dataRaw_unbornRm L' c cl g $$ HU Hkeep' with ⟨Hraw, HU⟩
  imodintro
  iexists D4
  iframe Hraw Hr HU

/-- (D6, d26b 2026-12-11; (a′) H7-d11 2026-12-09's `dataSnaps_unbornLost` before) **Before the birth, with the pin
unset**: the not-born snapshot map the member invariant lent the crash (`dataUnbornIn`'s second part) is its authority,
the pin's receipt being refuted by the body's unset pin. A crash that lost the directory with the pin set does not
happen: the made rows' `dataMkDur` keeps it ((b′), D29). -/
theorem dataSnaps_unbornAuth (L : GooseLocalGS GF) (c : DataN) (g : DataG) (made : Bool) (hm : made = false) :
    ⊢ dataSnapsB (hG := ⟨G, atCtxD L⟩) c g made -∗
      (ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin (hG := ⟨G, atCtxD L⟩) g.γps γk) -∗
      ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  subst hm
  iintro Hsnaps (Ha | ⟨%γk, Hp⟩)
  · iexact Ha
  isimp only [dataSnapsB, Bool.false_eq_true, ↓reduceIte] at Hsnaps
  iexfalso
  iunfold dataPin at Hp
  iunfold dataPinNone at Hsnaps
  icases dghostVar_agree g.γps _ _ _ _ $$ Hp Hsnaps with %h'
  cases h'

/-- (window; D6, d26b × bss 2026-12-11, replacing the window's `dataSnapsW_unbornLost`) `dataSnaps_unbornAuth` at the
window flag (`dataSnapsW`): out of the window at an unset pin (`made = false`, the made rows' `dataMkDur` refutes the
others), in it at the unset pin's quarter, which refutes a set pin as its half does. -/
theorem dataSnapsW_unbornAuth (L : GooseLocalGS GF) (c : DataN) (g : DataG) (w made : Bool)
    (hm : w = false → made = false) :
    ⊢ dataSnapsW (hG := ⟨G, atCtxD L⟩) c g w made -∗
      (ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin (hG := ⟨G, atCtxD L⟩) g.γps γk) -∗
      ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  cases w
  · iintro Hsnaps Ha
    ihave Hsnaps := (dataSnapsW_false c g made).1 $$ Hsnaps
    iapply dataSnaps_unbornAuth L c g made (hm rfl) $$ Hsnaps Ha
  · iintro Hsnaps (Ha | ⟨%γk, Hp⟩)
    · iexact Ha
    isimp only [dataSnapsW, ↓reduceIte] at Hsnaps
    iexfalso
    iapply dataPinQ_pinned g γk
    iframe Hp Hsnaps

/-- **The open backend's crash from the pinned handle** (`memberBackend_law_KeepB`'s first phase over the component's
payload): the commit invariant opened with the body's credit and closed on its crashed side with the token; bbolt's
crash (`backend.dbCrash`) or the closed file's (`fileHoldsMDurC_crash`) leaves the file at the durable data or the
pending commit's (D10: the payload's own pair, above the body's floor `x` and live if the open's `D0` is, its tie's
`γdt` half agreeing with the body's). The client's payload `KBc` is kept at the data the
crash left (`DataCl.KBat`; D1, 2026-12-09). -/
theorem dataBk_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataN) (cl : DataCl GF) (g : DataG) (o : DataO) (i0 J : Ino) (x : Nat) (D0 : backend.Data)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗ dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗
      dataBkOpen (hG := ⟨G, atCtxD L⟩) g o i0 -∗ ghostVar (GF := GF) o.γdt (1 : Qp).half (x, D0) -∗
      dataLive (hG := ⟨G, atCtxD L⟩) o -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D' : backend.Data, ⌜x ≤ cl.idx D' ∧ (dbLive D0 → dbLive D')⌝ ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        cl.KBc D' D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hc #Hcr #HH Hbo Hγ Hlive Hr
  iunfold dataBkOpen at Hbo
  icases Hbo with ⟨%γt, #Hpin, Htok, Hlc⟩
  imod dataHB_bk c cl g (γt, i0, o) $$ Hc HH Hpin with #Hbk
  iunfold bkHandle at Hbk
  icases Hbk with ⟨%γb, %P, %W, %Pk, %IC, %Out, %gic, %gout, #Hinv⟩
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : backend.Data, dbCrashKeep γb.db i0 Dl Dn ∗ dataKB o cl Dl Dn) ∨
      (∃ Dl Dn : backend.Data, dbFileDurC i0 Dn ∗ dataKB o cl Dl Dn))) $$ [Htok Hlc]
  · iunfold cmtInvKc at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, -, #Hinv⟩
    iinv Hinv with Hb Hclose
    imod lc_fupd_elim_later $$ Hlc Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    iunfold cmtBodyK at Hb
    icases Hb with (⟨%Dc, %Dl, Hrec, HK, -, -, -⟩ | ⟨-, (⟨%Dl, %Dn, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe Hrec HK
    · imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe Hrec HK
    · imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe Hfd HK
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  imod Hbody with Hbody
  icases Hbody with (⟨%Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · ihave ⟨-, -, HKc, HT⟩ := dataKB_live o cl Dl' Dn' $$ [Hlive HK]
    · iframe Hlive HK
    icases dataKBTie_agree o cl x D0 Dl' Dn' $$ Hγ HT with %hw
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γb.db i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    isplitr; · ipureintro; exact tie_out hw hD'
    iapply cl.KBat Dl' Dn' D' hD' $$ HKc
  · ihave ⟨-, -, HKc, HT⟩ := dataKB_live o cl Dl' Dn' $$ [Hlive HK]
    · iframe Hlive HK
    icases dataKBTie_agree o cl x D0 Dl' Dn' $$ Hγ HT with %hw
    isimp only [dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact tie_out hw (.inr rfl)
    isplitl [Hf']
    · unfold bbolt.fileHoldsMDurCI
      ileft; iexact Hf'
    iapply cl.KBat Dl' Dn' Dn' (.inr rfl) $$ HKc

/-- (ps2-f0e) **The crash-mode open's record at a crash, from its pinned handle** (`DataLeftCrash.lean`'s
`dbOpenF_crash`'s three steps over the component's payload; `dataBk_crash`'s sibling): the record (`recHandle` at the
pin `(i0, Dd)`, out of the registry with a later credit) and the body's token `g.γo` make `bkRecTok`, whose crash law
(`bkRecTok_crash`, the body's two credits) gives bbolt's crash record or the durable file the crash-mode `Close` left,
with the payload; (D10) the payload's tie agrees with the body's `γdt` half, and the crash (`backend.dbCrash`, or
`fileHoldsMDurC_crash`) leaves the file at the durable data or the pending commit's. The client's payload is kept at the
data the crash left (D1b, `KBat`; until then dropped). -/
theorem dataRec_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataN) (cl : DataCl GF) (g : DataG) (o : DataO) (i0 J : Ino) (Dd : backend.Data) (x : Nat)
    (D0 : backend.Data) (γo : GName)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗ dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗
      dataPinK (hG := ⟨G, atCtxD L⟩) g.γpr (i0, Dd, γo, o) -∗ token (GF := GF) γo -∗
      ghostVar (GF := GF) o.γdt (1 : Qp).half (x, D0) -∗ dataLive (hG := ⟨G, atCtxD L⟩) o -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D' : backend.Data, ⌜x ≤ cl.idx D' ∧ (dbLive D0 → dbLive D')⌝ ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        cl.KBc D' D' ∗ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hc Hl1 Hl2 #Hcr #HH #Hpin Htok Hγ Hlive Hr
  imod dataHB_rec c cl g (i0, Dd, γo, o) $$ Hc HH Hpin with #Hrh
  iunfold recHandle at Hrh
  icases Hrh with ⟨%KB, %IC, %Out, %gic, %gout, %P, %W, %Pk, %hKB, #Hra⟩
  subst hKB
  imod backend.bkRecTok_crash i0 Dd (dataKB o cl) γo $$ [Htok Hl1 Hl2] with Hbody
  · iframe Hcr Hl1 Hl2
    iunfold backend.bkRecTok
    iexists IC, Out, gic, gout, P, W, Pk
    iframe Hra Htok
  icases Hbody with (⟨%γd, %Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · ihave ⟨-, -, HKc, HT⟩ := dataKB_live o cl Dl' Dn' $$ [Hlive HK]
    · iframe Hlive HK
    icases dataKBTie_agree o cl x D0 Dl' Dn' $$ Hγ HT with %hw
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γd i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    isplitr; · ipureintro; exact tie_out hw hD'
    iapply cl.KBat _ _ D' hD' $$ HKc
  · ihave ⟨-, -, HKc, HT⟩ := dataKB_live o cl Dl' Dn' $$ [Hlive HK]
    · iframe Hlive HK
    icases dataKBTie_agree o cl x D0 Dl' Dn' $$ Hγ HT with %hw
    isimp only [dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact tie_out hw (.inr rfl)
    isplitl [Hf']
    · unfold bbolt.fileHoldsMDurCI
      ileft; iexact Hf'
    iapply cl.KBat _ _ Dn' (.inr rfl) $$ HKc

/-- (hKBnone) **What a crash reads of the opened record without its name**: the pin, its token and two credits. -/
theorem dataDbOpened_rec (L : GooseLocalGS GF) (c : DataN) (g : DataG) (ms : DataSub) (n : Nat) (i0 : Ino)
    (D : backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataDbOpened (GF := GF) c g ms n i0 D ⊢
      ∃ γo : GName, dataPinK g.γpr (i0, D, γo, g.o) ∗ token γo ∗ £ 1 ∗ £ 1 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold dataDbOpened
  rcases ms with _ | ⟨_, _, _ | ⟨_, _⟩⟩
  · iintro H; iexfalso; iexact H
  · iintro H; iexfalso; iexact H
  · iintro ⟨-, %γo, Hp, Ht, Hl1, Hl2, -⟩
    iexists γo
    iframe Hp Ht Hl1 Hl2

/-- (hKBnone, E #84 7590866513) **The owner's side of a crash-mode open's payload, at any crash**: `dataRec_crash`'s
first two steps (the record from the pin, `bkRecTok_crash`) without the file, for a crash that loses `db`: the payload
dropped keeps the client's owner side (`DataCl.KBdrop`), what `dataKBLeft`'s empty arm holds. -/
theorem dataRec_crashKB (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (g : DataG) (i0 : Ino) (Dd : backend.Data)
    (γo : GName) (o : DataO) :
    ⊢ £ 1 -∗ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗ dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗
      dataPinK (hG := ⟨G, atCtxD L⟩) g.γpr (i0, Dd, γo, o) -∗ token (GF := GF) γo -∗
      dataLive (hG := ⟨G, atCtxD L⟩) o ={⊤}=∗ cl.KBown := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hc Hl1 Hl2 #Hcr #HH #Hpin Htok Hlive
  imod dataHB_rec c cl g (i0, Dd, γo, o) $$ Hc HH Hpin with #Hrh
  iunfold recHandle at Hrh
  icases Hrh with ⟨%KB, %IC, %Out, %gic, %gout, %P, %W, %Pk, %hKB, #Hra⟩
  subst hKB
  imod backend.bkRecTok_crash i0 Dd (dataKB o cl) γo $$ [Htok Hl1 Hl2] with Hbody
  · iframe Hcr Hl1 Hl2
    iunfold backend.bkRecTok
    iexists IC, Out, gic, gout, P, W, Pk
    iframe Hra Htok
  -- (T1 × hKBnone) the open's payload is live (`dataLive o`), so not retired: `dataKB_live` gives `KBc`
  icases Hbody with (⟨%γd, %Dl', %Dn', -, HK⟩ | ⟨%Dl', %Dn', -, HK⟩)
  · ihave ⟨-, -, HKc, -⟩ := dataKB_live o cl Dl' Dn' $$ [Hlive HK]
    · iframe Hlive HK
    imodintro
    iapply cl.KBdrop Dl' Dn' $$ HKc
  · ihave ⟨-, -, HKc, -⟩ := dataKB_live o cl Dl' Dn' $$ [Hlive HK]
    · iframe Hlive HK
    imodintro
    iapply cl.KBdrop Dl' Dn' $$ HKc

/-- **The name `db` at a fresh generation** (a born member's, from the new claim): nothing logged, so the crash promise
holds at the floor `0`. -/
theorem dataDbNameFresh (L' : GooseLocalGS GF) (V' : Hist) (hV2 : V'.2 = []) (J i0 : Ino)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hfs : ∃ cx, theFs GF = some cx) :
    ⊢ osNames (L := atCtxD L') J (.only [go!"db"]) (DFrac.own 1) (namesOf V' J (.only [go!"db"])) ==∗
      dataDbNameW (hG := ⟨G, atCtxD L'⟩) J i0 := by
  iintro HdbN
  imod osCommitLb_zero (L := atCtxD L') with #Hlb
  imodintro
  iunfold dataDbNameW
  isplitr; · ipureintro; exact hfs
  iexists namesOf V' J (.only [go!"db"])
  isplitr; · ipureintro; rw [namesOf_cur_mem V' J _ _ (by simp [NameSet.Mem])]; exact hent
  iframe HdbN
  iunfold nameCrash
  iexists 0
  iframe Hlb
  ipureintro
  exact crashLeaves_mono (backend.crashLeaves_fresh V' hV2 J go!"db") (fun v hv => by unfold durNamed; rw [hv]; exact hent)

/-- **Slots pinned at the roots `R`, from the index names' claims** (`memberCrash.snapSlots_of` with the slots
`snapCrash.slotR`: no file-system invariant, the roots fixed; restcrash D-a). -/
theorem snapSlotsR_of (L : GooseLocalGS GF) (R : Roots) (sd : GoString) (J : Ino) (V : Hist)
    (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) : ∀ (l : List w64) (q qc : Qp),
    ⊢ osPathS (L := L) R sd (DFrac.own q) J -∗ osCallPerm (L := L) (callKey R sd) qc -∗
      ([∗list] i ∈ l, osNames (L := L) J (.only [snap.snapDBName i]) (DFrac.own 1)
        (namesOf V J (.only [snap.snapDBName i]))) -∗
      ([∗list] i ∈ l, snapCrash.slotR (hG := ⟨G, L⟩) R sd J V i) ∗
      ∃ (q' qc' : Qp), osPathS (L := L) R sd (DFrac.own q') J ∗ osCallPerm (L := L) (callKey R sd) qc'
  | [], q, qc => by
    iintro Hp Hc -
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iexists q, qc
    iframe Hp Hc
  | i :: l, q, qc => by
    iintro Hp Hc Hl
    icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨Hi, Hl⟩
    rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
    icases (osPathS_frac (L := L) R sd q.half q.half J).1 $$ Hp with ⟨Hp1, Hp2⟩
    icases (osCallPerm_split (L := L) (callKey R sd) qc.half qc.half).1 $$ Hc with ⟨Hc1, Hc2⟩
    icases snapSlotsR_of L R sd J V hfit l q.half qc.half $$ Hp2 Hc2 Hl with ⟨Hl, Hrest⟩
    isplitl [Hi Hp1 Hc1 Hl]
    · iapply BigSepL.bigSepL_cons.2
      isplitl [Hi Hp1 Hc1]
      · unfold snapCrash.slotR
        iexists DFrac.own q.half, qc.half
        iframe Hp1 Hc1 Hi
        ipureintro; exact hfit i
      · iexact Hl
    · iexact Hrest

/-- **The new generation's claim on the snapshot directory, carved at the roots `R`** (`memberCrash.snapDir_split`
with the pinned slots and directory claim `snapCrash.dirOwnRawR`; restcrash D-a). -/
theorem snapDir_splitR (L : GooseLocalGS GF) (R : Roots) (sd : GoString) (J : Ino) (V : Hist) (q qc : Qp)
    (E : CoPset) (hE : ↑osShN ⊆ E) (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) :
    ⊢ osSharedInv (L := L) R -∗ osPathS (L := L) R sd (DFrac.own q) J -∗
      osCallPerm (L := L) (callKey R sd) qc -∗
      osNames (L := L) J (.except []) (DFrac.own 1) (namesOf V J (.except [])) ={E}=∗
      ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, L⟩) R sd J V i) ∗
      osNames (L := L) J (.only [go!"db"]) (DFrac.own 1) (namesOf V J (.only [go!"db"])) ∗
      snapCrash.dirOwnRawR (hG := ⟨G, L⟩) R sd J V := by
  iintro #Hsh Hp Hc Hn
  imod WalFs.osNames_split_only L R V J E hE snap.snapDirNames [] bootSnap.snapNames_nodup
    (fun _ _ h => by simp at h) $$ Hsh Hn with ⟨Hr, Hl⟩
  rw [List.nil_append]
  unfold snap.snapDirNames
  icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨Hdb, Hl⟩
  rw [BigSepL.bigSepL_map]
  icases snapSlotsR_of L R sd J V hfit snap.allW64 q qc $$ Hp Hc Hl with ⟨Hs, Hrest⟩
  imodintro
  iframe Hs Hdb
  icases Hrest with ⟨%q', %qc', Hp, Hc⟩
  unfold snapCrash.dirOwnRawR
  iexists q', qc'
  iframe Hp Hc
  unfold snap.snapDirNames
  iexact Hr

theorem walk_one {m : Tree} {j J : Ino} {a : GoString} (h : walk m (.dir j) [a] = some (.dir J)) :
    m.entry j a = some (.dir J) := by
  simp only [walk] at h
  split at h
  · rename_i n hn
    cases n with
    | dir jm =>
      simp only [Option.some.injEq] at h
      rw [hn, h]
    | file i => simp at h
  · cases h

/-- A one-step durable spine followed by a durable spine. -/
theorem osSpineDur_join (L : GooseLocalGS GF) (j J' J : Ino) (b : GoString) (cs : List GoString) :
    ⊢ osSpineDur (hG := ⟨G, L⟩) j [b] J' -∗ osSpineDur (hG := ⟨G, L⟩) J' cs J -∗
      osSpineDur (hG := ⟨G, L⟩) j (b :: cs) J := by
  rw [osSpineDur_cons (hG := ⟨G, L⟩), osSpineDur_cons (hG := ⟨G, L⟩)]
  iintro ⟨%h, %J1, Hn, %hc, Hc, Hs⟩ Hs'
  rw [osSpineDur_nil (hG := ⟨G, L⟩)]
  icases Hs with %e
  subst e
  iexists h, J1
  iframe Hn Hc Hs'
  ipureintro; exact hc

/-- (T1/X1) **The names a crash leaves beside the spine**: in the data directory `jd` only `.touch` (nothing or a file)
and `member`, in the member directory `jm` only `.touch` (nothing or a file) and `snap`: what the made idle arm's
`touchLeft`/`namesIn` on the new generation's records need. -/
def dataLeftV (m : Tree) (jd jm : Ino) : Prop :=
  touchP (m.entry jd) ∧ (∀ b, (m.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
  touchP (m.entry jm) ∧ (∀ b, (m.entry jm b).isSome → b ∈ [go!".touch", go!"snap"])

/-- A settled record's names, at every crash, from its names now. -/
theorem leftHist_of_settled (j : Ino) (h : NamesH) (l : List GoString) (hs : namesSettled j h) (hi : namesIn h l)
    (ht : touchP (fun b => h.cur !! b)) :
    ∀ K, touchP (h.valAfter j K) ∧ ∀ b, (h.valAfter j K b).isSome → b ∈ l := by
  intro K
  refine ⟨?_, fun b hb => hi b (by rw [← hs K b]; exact hb)⟩
  unfold touchP; rw [hs K]; exact ht

/-- `dataLeftV` from the old records' facts at every crash and the region's conclusion at one. -/
theorem dataLeftV_of (m : Tree) (jd jm : Ino) (hd hm : NamesH) (K : Nat → Prop)
    (hf : (touchP (hd.valAfter jd K) ∧ ∀ b, (hd.valAfter jd K b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (touchP (hm.valAfter jm K) ∧ ∀ b, (hm.valAfter jm K b).isSome → b ∈ [go!".touch", go!"snap"]))
    (eD : ∀ b, b ≠ go!"member" → m.entry jd b = hd.valAfter jd K b)
    (eM : ∀ b, b ≠ go!"snap" → m.entry jm b = hm.valAfter jm K b) : dataLeftV m jd jm := by
  refine ⟨?_, fun b hb => ?_, ?_, fun b hb => ?_⟩
  · unfold touchP; rw [eD _ (by decide)]; exact hf.1.1
  · by_cases e : b = go!"member"
    · subst e; simp
    · rw [eD b e] at hb; exact hf.1.2 b hb
  · unfold touchP; rw [eM _ (by decide)]; exact hf.2.1
  · by_cases e : b = go!"snap"
    · subst e; simp
    · rw [eM b e] at hb; exact hf.2.2 b hb

/-- The new generation's record of `.except [x]`'s names, from the crashed tree's (`namesIn`). -/
theorem namesIn_namesOf_except (V : Hist) (j : Ino) (x : GoString) (l : List GoString) (hx : x ∈ l)
    (hn : ∀ b, (V.now.entry j b).isSome → b ∈ l) : namesIn (namesOf V j (.except [x])) l := by
  intro b hb
  by_cases e : b = x
  · subst e; exact hx
  · rw [namesOf_cur_mem V j _ b (by simp [NameSet.Mem, e])] at hb; exact hn b hb

/-- `touchLeft` depends on the probe name alone. -/
theorem touchLeft_congr (L : GooseLocalGS GF) (h h' : NamesH) (e : h.cur !! go!".touch" = h'.cur !! go!".touch") :
    touchLeft (hG := ⟨G, L⟩) h ⊢ touchLeft (hG := ⟨G, L⟩) h' := by
  unfold touchLeft
  rw [e]

/-- (T1/X1/X4/X5) **The made idle arm at the new generation `L'`**, from `dataSnapOpen`'s outputs at a crashed tree with
`member/snap` at `jm`/`js`: the arm's top-level records at the spine's names only (settled, `.touch` absent), the claims
beside the spine at the new generation's settled records with what the crash left at their probe names (`touchLeft`, from
`touch_crash` at the whole records `namesOf V' j (.except [])`, whose `.touch` they share) and their names (`namesIn`). -/
theorem dataIdleFresh_made (L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (o : Option backend.Data) (V' : Hist)
    (hV2 : V'.2 = []) (jd jm js : Ino) (blank : Bool) (hrd : (c.dd, jd) ∈ c.R)
    (hnI : namesIn (namesOf V' jd (.except [])) [go!".touch", go!"member"])
    (hnM : namesIn (namesOf V' jm (.except [])) [go!".touch", go!"snap"]) :
    ⊢ osNames (L := atCtxD L') jd (.except [go!"member"]) (DFrac.own 1) (namesOf V' jd (.except [go!"member"])) -∗
      osNames (L := atCtxD L') jm (.except [go!"snap"]) (DFrac.own 1) (namesOf V' jm (.except [go!"snap"])) -∗
      touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jd (.except [])) -∗
      touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jm (.except [])) -∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js -∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member"] jm -∗
      dataSnapCall L' c -∗
      osNames (L := atCtxD L') js (.only [go!"db"]) (DFrac.own 1) (namesOf V' js (.only [go!"db"])) -∗
      dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) blank o -∗
      snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd cl.imgC
        (fun _ : w64 => iprop(False)) -∗
      dataIdleFresh L' c cl o := by
  have hn1 : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"] := fun b hb =>
    hnI b (by rw [namesOf_except_cur']; exact hb)
  have hn2 : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"] := fun b hb =>
    hnM b (by rw [namesOf_except_cur']; exact hb)
  iintro Hjd Hjm Ht1 Ht2 #Hsp #Hspm Hcall HdbN Hsdb Hraw
  ihave Ht1 := touchLeft_congr (atCtxD L') _ (namesOf V' jd (.except [go!"member"]))
    (by rw [namesOf_except_cur', namesOf_cur_mem V' jd _ _ (by simp [NameSet.Mem])]) $$ Ht1
  ihave Ht2 := touchLeft_congr (atCtxD L') _ (namesOf V' jm (.except [go!"snap"]))
    (by rw [namesOf_except_cur', namesOf_cur_mem V' jm _ _ (by simp [NameSet.Mem])]) $$ Ht2
  iunfold dataIdleFresh
  iexists jd, (⟨(∅ : Ents).insert go!"member" (.dir jm), [], (∅ : Ents).insert go!"member" (.dir jm)⟩ : NamesH), blank
  isplitr
  · ipureintro; exact ⟨hrd, namesSettled_of_nil _ _ rfl rfl⟩
  isplitr
  · ipureintro; intro b hb
    by_cases e : b = go!"member"
    · subst e; simp
    · simp [e] at hb; exact absurd hb.symm e
  isplitr
  · iunfold touchLeft; ileft; ipureintro; simp
  iright
  iexists jm, (⟨(∅ : Ents).insert go!"snap" (.dir js), [], (∅ : Ents).insert go!"snap" (.dir js)⟩ : NamesH)
  isplitr
  · ipureintro; exact ⟨by simp, namesSettled_of_nil _ _ rfl rfl⟩
  iunfold dataMemberIdle
  isplitr
  · ipureintro; intro b hb
    by_cases e : b = go!"snap"
    · subst e; simp
    · simp [e] at hb; exact absurd hb.symm e
  isplitr
  · iunfold touchLeft; ileft; ipureintro; simp
  iright
  iexists js, namesOf V' js (.only [go!"db"])
  isplitr
  · ipureintro; exact ⟨by simp, namesOf_nil_settled V' hV2 js _⟩
  isplitl [Hjd Hjm Ht1 Ht2]
  · iexists namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"])
    isplitr
    · ipureintro
      exact ⟨namesOf_nil_settled V' hV2 jd _, namesOf_nil_settled V' hV2 jm _,
        namesIn_namesOf_except V' jd _ _ (by simp) hn1, namesIn_namesOf_except V' jm _ _ (by simp) hn2⟩
    iframe Hjd Ht1 Hjm Ht2
  iframe Hsp Hspm Hcall HdbN Hsdb Hraw

/-- (reshape, 2026-12-09) **The snapshot directory's claims at a new generation, from the whole ones**: the path's
claims (`.only [member]` of `jd`, `.only [snap]` of `jm`) split out of the data and member directories' whole claims, made
durable (`osNames_fresh_dur`, keeping half), the halves the path `osPathS` at `½`; the directory's whole claim split by
`snapDir_split` into the slots, the claim on `db` and `snapDirOwnRaw`. Left: the two directories' claims but the path. -/
theorem dataSnapOpen (L' : GooseLocalGS GF) (c : DataN) (V' : Hist) (hV2 : V'.2 = []) (jd jm J : Ino)
    (hrd : (c.dd, jd) ∈ c.R) (h1 : V'.now.entry jd go!"member" = some (.dir jm))
    (h2 : V'.now.entry jm go!"snap" = some (.dir J))
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i)) (nec : FsNoErrAll) :
    ⊢ osSharedInv (L := atCtxD L') c.R -∗
      osNames (L := atCtxD L') jd (.except []) (DFrac.own 1) (namesOf V' jd (.except [])) -∗
      osNames (L := atCtxD L') jm (.except []) (DFrac.own 1) (namesOf V' jm (.except [])) -∗
      dataSnapOwnJ L' c -∗
      osNames (L := atCtxD L') J (.except []) (DFrac.own 1) (namesOf V' J (.except [])) ={⊤}=∗
      osNames (L := atCtxD L') jd (.except [go!"member"]) (DFrac.own 1) (namesOf V' jd (.except [go!"member"])) ∗
      osNames (L := atCtxD L') jm (.except [go!"snap"]) (DFrac.own 1) (namesOf V' jm (.except [go!"snap"])) ∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] J ∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member"] jm ∗
      snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) J V' ∗
      ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) J V' i) ∗
      osNames (L := atCtxD L') J (.only [go!"db"]) (DFrac.own 1) (namesOf V' J (.only [go!"db"])) ∗
      dataSnapCall L' c := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  have hcx := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro #Hsh Hd Hm Hio HJ
  imod WalFs.osNames_split_only (atCtxD L') c.R V' jd ⊤ (by simp) [go!"member"] [] (by simp) (by simp) $$ Hsh Hd
    with ⟨Hd, Hd1⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hd1 with Hd1
  imod WalFs.osNames_split_only (atCtxD L') c.R V' jm ⊤ (by simp) [go!"snap"] [] (by simp) (by simp) $$ Hsh Hm
    with ⟨Hm, Hm1⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hm1 with Hm1
  rw [List.nil_append, List.nil_append]
  imod osCommitLb_zero (L := atCtxD L') with #Hlb
  ihave Hs0 : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) J [] J) $$ []
  · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
  imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jm J go!"snap" [] J h2 $$ Hlb Hm1 Hs0 with ⟨Hm1, #Hs1⟩
  ihave Hs0m : iprop(osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [] jm) $$ []
  · rw [osSpineDur_nil (hG := ⟨G, atCtxD L'⟩)]; ipureintro; rfl
  imod crashK.osNames_fresh_dur (hG := ⟨G, atCtxD L'⟩) V' hV2 jd jm go!"member" [] jm h1 $$ Hlb Hd1 Hs0m
    with ⟨Hd1, #Hsm⟩
  ihave #Hs2 := osSpineDur_join (atCtxD L') jd jm J go!"member" [go!"snap"] $$ Hsm Hs1
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) c.R (by simp) $$ Hsh with %hRok
  ihave Hp : iprop(osPathS (L := atCtxD L') c.R (config.snapDirOf c.dd) (DFrac.own (1 : Qp).half) J) $$ [Hd1 Hm1]
  · iunfold osPathS
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hrd, ?_, hsd⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (unfold NameOk; decide)
    simp only [osSpine]
    iexists namesOf V' jd (.only [go!"member"]), jm
    iframe Hd1
    isplitr; · ipureintro; rw [namesOf_cur_mem V' jd _ _ (by simp [NameSet.Mem])]; exact h1
    iexists namesOf V' jm (.only [go!"snap"]), J
    iframe Hm1
    isplitr; · ipureintro; rw [namesOf_cur_mem V' jm _ _ (by simp [NameSet.Mem])]; exact h2
    ipureintro; rfl
  iunfold dataSnapOwnJ at Hio
  icases Hio with ⟨#Hinv, Hc⟩
  have hcs := osCallPerm_split (L := atCtxD L') (callKey c.R (config.snapDirOf c.dd)) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hcs
  icases hcs.1 $$ Hc with ⟨Hc, Hcc⟩
  imod snapDir_splitR (atCtxD L') c.R (config.snapDirOf c.dd) J V' (1 : Qp).half (1 : Qp).half ⊤ (by simp) hfit
    $$ Hsh Hp Hc HJ with ⟨Hsl, Hdb, Hown⟩
  imodintro
  iframe Hd Hm Hs2 Hsm Hdb Hown Hsl
  iunfold dataSnapCall
  isplitr
  · ipureintro; exact ⟨hRok, bkImage.pathFits_backendPathOf_of_snapDB hfit, hsd⟩
  iframe Hinv
  iexists (1 : Qp).half; iexact Hcc

/-- (D6, d26b 2026-12-11) **`dataIdleFresh_crash3`, the snapshot directory's crash the caller's**: the wand crosses
the directory into the new generation's raw form, given the crashed tree's lookup, the crash's files outside it, T7's
`snapDirKeptF` and the new generation's claims on it (from `dataSnapOpen`); the raw idle's crash
(`dataIdleFresh_crash3`: `snapDirRaw_crash`) or the leftover body's (`dataBody_crash_firstLeft`: its invariant,
`dataSnap_crashU`). -/
theorem dataIdleFresh_crash3W (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : DataN) (cl : DataCl GF) (o : Option backend.Data)
    (jd js : Ino) (hs : NamesH) (blank : Bool) (P : IProp GF)
    (hrd : (c.dd, jd) ∈ c.R) (hss : namesSettled js hs)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jm J, V'.now.entry jd go!"member" = some (.dir jm) → V'.now.entry jm go!"snap" = some (.dir J) →
      jd ∈ Js ∧ jm ∈ Js ∧ J ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))
    (hV : ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → dataLeftV V'.now jd jm) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapOwnJ L' c -∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs -∗ dataSnapDbIdle L hs blank o -∗
      (∀ Dx : List Ino, ⌜lookupH c.R V' (config.snapDirOf c.dd) = some (.dir js)⌝ -∗
        ⌜∀ x ∈ Dx, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
          V'.now.entry js go!".touch" ≠ some (.file x)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
        snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd) -∗
        snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' -∗
        ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' i) ={⊤}=∗
        ∃ D4 : List Ino, snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd cl.imgC
            (fun _ : w64 => iprop(False)) ∗ P ∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V') ={⊤}=∗
      ∃ D' : List Ino, dataIdleFresh L' c cl o ∗ P ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs Hown #Hsp Hdbn Hdbi Hna
  imod osSharedInv_rootsOk (L := atCtxD L) c.R (E := ⊤) (by simp) $$ Hsi with %hRok
  -- the spine, at the crashed tree
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := memberCrash.walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd js := .step jm _ js tDm h2
  obtain ⟨-, -, -, hdm, hdJ, hmJ⟩ := memberCrash.spineDirs hw hrd h1 h2
  -- (T1) the probe names beside the spine, from the crash rest
  obtain ⟨htd, hnd, htm, hnm⟩ := hV jm h1
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
    htd (fun i hi => hD i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (namesOf_except_cur' V' jm _) htm (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hdm)
      · exact hD i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hDjs : ∀ x ∈ D2 ++ (D1 ++ D), ∀ b, V'.now.entry js b ≠ some (.file x) := by
    intro x hx b
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hmJ)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hdJ)
    · exact hD x h js _ tDJ
  generalize eD0 : D2 ++ (D1 ++ D) = D0 at hDjs ⊢
  ihave #Hpd : osPathDur (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) js $$ []
  · iunfold osPathDur
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hrd, ?_, hsd⟩
      intro c' hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact memberCrash.nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hsp
  imod memberCrash.osPathDur_lookup Q (atCtxD L) (atCtxD L') D0 tt V' c.R ⊤ (by simp) _ js $$ Hsi Hr Hpd
    with ⟨%hJ, Hr⟩
  ihave #Hkr := memberCrash.snapDirKeptR_of (atCtxD L) c.R V' _ js hJ $$ Hpd
  -- the name `db`, settled, as the crash keeps it
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((js, NameSet.only [go!"db"], hs), DFrac.own 1)] $$ [Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D0 tt V' c.R _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" :=
    (hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])).trans (hss K go!"db")
  -- the new generation's claims and the snapshot directory's rights
  obtain ⟨hjd, hjm, hjJ⟩ := hJs jm js h1 h2
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hdm)).2 hjm) $$ HJs with ⟨Hjm, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hmJ)).2 ((List.mem_erase_of_ne (Ne.symm hdJ)).2 hjJ)) $$ HJs
    with ⟨HJ, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm js hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hown HJ
    with ⟨Hjd', Hjm', #Hsp', #Hspm, Hdo, Hslots, HdbN, Hcall'⟩
  -- the `db` file
  ihave Hdb : iprop(|={⊤}=> ∃ Dd : List Ino,
      ⌜∀ x ∈ Dd ++ D0, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x)⌝ ∗
      dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) blank o ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (Dd ++ D0) tt V') $$ [Hdbi Hr]
  · have hDD : ∀ x ∈ D0, (∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x) := fun x hx =>
      ⟨fun i => hDjs x hx _, hDjs x hx _⟩
    iunfold dataSnapDbIdle at Hdbi
    icases Hdbi with (%hn | ⟨%i, %hi, Hf⟩)
    · imodintro
      iexists []
      simp only [List.nil_append]
      isplitr; · ipureintro; exact hDD
      iframe Hr
      iunfold dataSnapDbIdle
      ileft; ipureintro
      exact ⟨by rw [memberCrash.namesOf_only_cur, eDb]; exact hn.1, hn.2⟩
    have hdb : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
    have hiD : i ∉ D0 := fun hm => hDjs i hm _ hdb
    have hDi : ∀ x ∈ [i] ++ D0, (∀ k, V'.now.entry js (snap.snapDBName k) ≠ some (.file x)) ∧
        V'.now.entry js go!".touch" ≠ some (.file x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdb (.inr (snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdb (.inr (by decide))⟩
      · exact hDD x h
    have hi' : (namesOf V' js (.only [go!"db"])).cur !! go!"db" = some (.file i) := by
      rw [memberCrash.namesOf_only_cur]; exact hdb
    icases Hf with (⟨%ho, Hf⟩ | Hf)
    · icases bbolt.fileInitC_crash Q (atCtxD L) (atCtxD L') D0 tt V' i hiD ⟨js, go!"db", hdb⟩ $$ Hr Hf
        with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append] at hDi ⊢
      isplitr; · ipureintro; exact hDi
      iframe Hr
      iunfold dataSnapDbIdle
      iright; iexists i
      isplitr; · ipureintro; exact hi'
      ileft; iframe Hf; ipureintro; exact ho
    iunfold dataDbLeftAt at Hf
    icases Hf with (⟨Hf, %hD0⟩ | ⟨%hb, Hf⟩)
    · icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D0 tt V' i hiD ⟨js, go!"db", hdb⟩ (o.getD ∅)
        $$ Hr Hf with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append] at hDi ⊢
      isplitr; · ipureintro; exact hDi
      iframe Hr
      iunfold dataSnapDbIdle
      iright; iexists i
      isplitr; · ipureintro; exact hi'
      iright; iunfold dataDbLeftAt; ileft; iframe Hf; ipureintro; exact hD0
    · ihave Hf := bbolt.fileHoldsMDurS_dur (hG := ⟨G, atCtxD L⟩) i (o.getD ∅) $$ Hf
      icases fileHoldsMDurS_crash Q (atCtxD L) (atCtxD L') D0 tt V' i hiD ⟨js, go!"db", hdb⟩ (o.getD ∅)
        $$ Hr Hf with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append] at hDi ⊢
      isplitr; · ipureintro; exact hDi
      iframe Hr
      iunfold dataSnapDbIdle
      iright; iexists i
      isplitr; · ipureintro; exact hi'
      iright; iunfold dataDbLeftAt; iright; iframe Hf; ipureintro; exact hb
  imod Hdb with ⟨%Dd, %hDd, Hdbi', Hr⟩
  -- the snapshot directory across the crash (the caller's: its raw form, or its invariant)
  ihave #Hk : iprop(snapCrash.snapDirKeptF (hG := ⟨G, atCtxD L⟩) c.R V' (config.snapDirOf c.dd)) $$ []
  · iunfold snapCrash.snapDirKeptF; iunfold memberCrash.snapDirKeptR at Hkr; iexact Hkr
  imod Hna $$ %(Dd ++ D0) %hJ %hDd Hr Hk Hdo Hslots with ⟨%D4, Hna', HP, Hr⟩
  -- the made idle arm at `L'`
  imodintro
  subst eD0
  iexists D4 ++ Dd ++ D2 ++ D1
  simp only [List.append_assoc]
  iframe Hr Hsp' HP
  iapply dataIdleFresh_made L' c cl o V' hV2 jd jm js blank hrd
    (fun b hb => hnd b (by rw [namesOf_except_cur'] at hb; exact hb))
    (fun b hb => hnm b (by rw [namesOf_except_cur'] at hb; exact hb))
    $$ Hjd' Hjm' Ht1 Ht2 Hsp' Hspm Hcall' HdbN Hdbi' Hna'


/-- **A fresh member's data directory at rest crosses a crash, `member/snap` present** (the fresh-rows lemma's arm 3,
H7-restcrash 2026-12-09): from `dataIdleFresh_crash12`'s third disjunct (the durable spine `member/snap` at `js`, the
settled claim on `db` and its file, the snapshot directory raw with its authority) with the new generation's whole
claims `Js` and the snapshot directory's rights `dataSnapOwnJ` (the data directory's whole call permission: the
directory's spine is durable, so compLeftRows' (α) takes the spine instead), the made idle arm at `L'`, with the
spine. The spine resolves at the crashed tree (`osSpineDur_crash`), so the snapshot directory is kept
(`snapDirKeptR_of`); the `db` file crosses in its own form (`fileInitC_crash`, `fileHoldsMDurC_crash`,
`fileHoldsMDurS_crash`); the raw snapshot directory crosses with its files and authority (`snapDirRaw_crash` at the bare images, D6
d26b 2026-12-11; until then at an authority allocated empty here, `snapDirRaw_joinNA`/`splitNA`). The arm's records of the data and member
directories' names (`h`, `hm`) are not tied to its claims (which are on the path's complements), so the new ones are
the settled records of the path's names. -/
theorem dataIdleFresh_crash3 (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : DataN) (cl : DataCl GF) (o : Option backend.Data)
    (jd js : Ino) (hs : NamesH) (blank : Bool)
    (hrd : (c.dd, jd) ∈ c.R) (hss : namesSettled js hs)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jm J, V'.now.entry jd go!"member" = some (.dir jm) → V'.now.entry jm go!"snap" = some (.dir J) →
      jd ∈ Js ∧ jm ∈ Js ∧ J ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))
    (hV : ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → dataLeftV V'.now jd jm) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L) c.R -∗ osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapOwnJ L' c -∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs -∗ dataSnapDbIdle L hs blank o -∗
      snapCrash.snapDirRaw (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) c.γd cl.imgC
        (fun _ : w64 => iprop(False)) ={⊤}=∗
      ∃ D' : List Ino, dataIdleFresh L' c cl o ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi #Hsi' HJs Hown #Hsp Hdbn Hdbi Hraw
  imod dataIdleFresh_crash3W Q L L' D tt V' Js c cl o jd js hs blank iprop(emp) hrd hss hfs hV2 hw hJs hsd hfit hD hV
    $$ Hr Hsi Hsi' HJs Hown Hsp Hdbn Hdbi [Hraw] with ⟨%D', Hidle, -, Hsp', Hr⟩
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDirRaw_crash (nec := nec) Q (atCtxD L) (atCtxD L') Dx tt V' hV2 c.R js
        (config.snapDirOf c.dd) c.γd cl.imgC cl.imgC (fun _ => iprop(False)) (fun _ => iprop(False)) hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hraw Hsi [] [] Hk Hr Hdo Hslots with ⟨%D4, Hraw', Hr⟩
    · iintro !> %j H; iexact H
    · iintro !> %j %Dt H; iexact H
    imodintro; iexists D4; iframe Hraw' Hr
  imodintro; iexists D'; iframe Hidle Hsp' Hr

/-- (#92 item 4 gap 4) **`first` at a `member/snap` a crashed first start left** (`dataFirstLeft`): the idle's arm-3
rest crash (`dataIdleFresh_crash3`). The spine resolves at the crashed tree, so the snapshot directory's path resolves
(the crash's premise `hlk`) and `dataSnapNew` gives the new generation's rights on it and its whole claim, which joins
`Js`; the abstract state is at rest (`d.pend = none`), so the crash outcome is `d`; the images were never set
(`dataSnapsB … false`), so the unborn mark and the snapshot map's authority come back as at the lost directory
(`dataSnaps_unbornLost`); the carry is `first`'s (`dataCarry_first`); the returned idle's tie is the spine. (Arm 3, D6
d26b 2026-12-11) The boot allocated the directory's invariant and set the pin, so the directory crosses from its
invariant (`dataSnap_crashU`, one-shot keep from T7's `snapDirKeptF` of the durable spine) into the idle's raw form with
its files and authority; the unborn mark comes back through it. -/
theorem dataBody_crash_firstLeft (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js)
    (hlk : ∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
      V'.now.entry jm go!"snap" = some (.dir J) → lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J))
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') c.R -∗ £ 1 -∗ £ 1 -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapNew L' c V' -∗
      dataH (hG := ⟨G, atCtxD L⟩) c cl g -∗ dataFirstLeft (hG := ⟨G, atCtxD L⟩) c cl g d -∗
      dataUnbornIn (hG := ⟨G, atCtxD L⟩) c g .first ={⊤}=∗
      ∃ (d' : DataAbs) (born : Bool) (D' : List Ino), ⌜dataAbsCrashP .first d d'⌝ ∗
        dataUnbornOut (hG := ⟨G, atCtxD L⟩) c g .first ∗
        dataIdle L' c cl born d' ∗ dataCarryAt L' c cl g .first born d' ∗ dataSnapIdleTie L' c V' born ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  simp only [dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 HJs Hsn #HH Hb Hun
  iunfold dataFirstLeft at Hb
  icases Hun with ⟨Hun, -⟩
  icases Hb with ⟨%blank, %jd, %js, %hs, %b, %hp, Hfr, HKL, ⟨%x, ⟨Hix, -⟩, %hfl⟩, #Hsp, Hlh, Hdbn, Hdbi, -, -, -,
    Hsnaps, -⟩
  obtain ⟨hpn, hrd, -, -, -, hss⟩ := hp
  obtain ⟨hxz, -⟩ := hfl
  ihave #Hsi : osSharedInv (L := atCtxD L) c.R $$ [HH]
  · iunfold dataH at HH; icases HH with ⟨#Hsi, -⟩; iexact Hsi
  -- (T1/T2/X5) the body's halves of the claims beside the spine: their names at every crash, the one-step spine to `jm`
  iunfold dataLeftHalves at Hlh
  icases Hlh with ⟨%jm0, %hd0, %hm0, %hlh, #Hspm, Hcd, Hcm⟩
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member"] jd jm0
    $$ Hsi Hr Hspm with ⟨%hwk0, Hr⟩
  have hem0 := walk_one hwk0
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd0), DFrac.own (1 : Qp).half),
      ((jm0, NameSet.except [go!"snap"], hm0), DFrac.own (1 : Qp).half)] $$ [Hcd Hcm]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have hV : ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → dataLeftV V'.now jd jm := by
    intro jm h'
    rw [hem0] at h'
    obtain rfl : jm0 = jm := by simpa using h'
    exact dataLeftV_of V'.now jd jm0 hd0 hm0 K (hlh K)
      (fun b hb => hK3 (jd, NameSet.except [go!"member"], hd0) (by simp) b (by simp [NameSet.Mem, hb]))
      (fun b hb => hK3 (jm0, NameSet.except [go!"snap"], hm0) (by simp) b (by simp [NameSet.Mem, hb]))
  -- the spine resolves at the crashed tree: the snapshot directory's rights and claim from `dataSnapNew`
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have hlj := hlk jd jm js hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hn | ⟨%J, %hJ, Hown, HJn⟩)
  · exact absurd hlj (hn js)
  rw [hlj] at hJ
  obtain rfl : js = J := by simpa using hJ
  have hJs' : ∀ jm' J', V'.now.entry jd go!"member" = some (.dir jm') → V'.now.entry jm' go!"snap" = some (.dir J') →
      jd ∈ js :: Js ∧ jm' ∈ js :: Js ∧ J' ∈ js :: Js := by
    intro jm' J' e1 e2
    rw [h1] at e1
    obtain rfl : jm = jm' := by simpa using e1
    rw [h2] at e2
    obtain rfl : js = J' := by simpa using e2
    obtain ⟨hjd, hjm⟩ := hJs jd hrd
    exact ⟨List.mem_cons_of_mem _ hjd, List.mem_cons_of_mem _ (hjm jm h1), List.mem_cons_self⟩
  ihave HJs2 : iprop([∗list] j ∈ js :: Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1)
      (namesOf V' j (.except []))) $$ [HJn HJs]
  · iapply BigSepL.bigSepL_cons.2
    iframe HJn HJs
  ihave Hdbi := dataSnapDbIdleH_idle L hs blank d.db $$ Hdbi
  imod dataIdleFresh_crash3W Q L L' D tt V' (js :: Js) c cl d.db jd js hs blank (walUnbornG (GF := GF) g.γbn) hrd hss
    hfs hV2 hw hJs' hsd hfit (hD jd hrd) hV $$ Hr Hsi Hsi' HJs2 Hown Hsp Hdbn Hdbi [Hc1 Hc2 Hsnaps Hun]
    with ⟨%D', Hidle, Hout, #Hsp', Hr⟩
  · iintro %Dx %hJ' %hDx Hr #Hk Hdo Hslots
    ihave Hkept : iprop(dataKeptW L c V') $$ []
    · iunfold dataKeptW
      iintro %dq %j Hp
      iunfold snapCrash.snapDirKeptF at Hk
      ihave %h := Hk $$ Hp
      imodintro; iframe Hp; ipureintro; exact h
    imod dataSnap_crashU Q L L' Dx tt V' c cl g js nec hV2 hJ' (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
      $$ Hc1 Hc2 Hcr Hkept HH Hsnaps Hdo Hslots Hr Hun with ⟨%D4, Hraw, Hun, Hr⟩
    imodintro; iexists D4; iframe Hraw Hun Hr
  have hc : dataAbsCrash d d := .inl (by cases d; simp_all)
  imodintro
  iexists d, false, D'
  isplitr; · ipureintro; exact .inl hc
  isplitl [Hout]; · iexact Hout
  isplitl [Hidle]
  · unfold dataIdle
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact hpn
    iexact Hidle
  isplitl [Hfr Hix HKL]
  · iapply dataCarry_first L L' c cl g hc (Dd := d.db.getD ∅) (.inl ⟨rfl, .inl hpn⟩) x hxz
    iframe HKL Hfr Hix
  isplitr
  · unfold dataSnapIdleTie; iright; iright; iexists jd, js
    isplitr; · ipureintro; exact hrd
    iexact Hsp'
  iexact Hr


/-- `first`: route (A)'s claims (`crashRest_region'` over `dataClW`, the probes' files `touch_crash`), the `db` row
(`dbKeepF_crashD`) and, once `member/snap` is made, the snapshot directory's invariant (`snapDir_crash_law_holds`, from
the handle `γps` pins). In the window (`w`, #92 7608694065: `member/snap` made, its invariant not yet allocated) the
directory is rebuilt raw from the new generation's claims (`snapCrash.snapDirRawNA_fresh`, the body's whole-claim half
giving its names, `dataWinH`), and the images' map never left `compX.unborn` (`dataSnaps_unbornLost` at `false`). -/
theorem dataBody_crash_first : dataBodyCrashAt (GF := GF) (G := G) .first := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  have hfs0 := hfs
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  simp only [dataBodyAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb Hun
  icases Hb with (Hb | Hb)
  rotate_left
  · iapply dataBody_crash_firstLeft Q L L' D tt V' Js c cl g d hfs0 hV2 hw hJs hlk hsd hfit hD
      $$ Hr Hcr Hsi' Hc1 Hc2 HJs Hsn HH Hb Hun
  simp only [dataUnbornIn, dataUnbornOut, dataCarryAt]
  imod osSharedInv_rootsOk (L := atCtxD L') c.R (E := ⊤) (by simp) $$ Hsi' with %hRok
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, HKL, ⟨%x, ⟨Hix, -⟩, %hfl⟩, Hdirs, Hdb, Hsnaps, -⟩
  obtain ⟨hft, hgone, hmk⟩ := htie
  obtain ⟨hxz, -⟩ := hfl
  iunfold dataDirsF at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH, hWin⟩ := hdirs
  iunfold dataH at HH
  icases HH with ⟨#Hsi, #Hreg⟩
  ihave Hcl := dataClW_claims (atCtxD L) w jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R (dataClW w jd cd ms) n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, Hcl⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have hKc : ∀ cc ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ cc.ents → y < n → K y := fun cc hc y x X hy hlt => by
    rw [← dataClW_hs w jd cd ms] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact hK2 c0 hc0 y x X hy hlt
  have hP := hH K hKc
  have hG0 := hgone K hKc
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (dataClW_jd w jd cd ms) hK3
  obtain ⟨hn1, ht1, hm1⟩ := hP
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
    (by rw [eD]; exact ht1) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  have hnI : namesIn (namesOf V' jd (.except [])) [go!".touch", go!"member"] := by
    intro b hb; rw [namesOf_except_cur', eD] at hb; exact hn1 b hb
  rcases hm1 with ⟨hmn, hbl⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
  · -- `member` lost: `db` gone
    have hz := hG0 (by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataDbGoneK]
      exact .inl (by rw [hmn]; simp))
    obtain ⟨d', hc, hp', hz'⟩ := first_out_gone hft hz
    ihave HH : iprop(dataH (hG := ⟨G, atCtxD L⟩) c cl g) $$ []
    · iunfold dataH; iframe Hsi Hreg
    have hmf : w = false → DataSub.snapMade ms = false := by
      intro hw0
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> try rfl
      exfalso
      have h := (hmk hw0 rfl K hKc jm cm js hs rfl).1
      rw [hmn] at h; cases h
    icases Hun with ⟨Hout, Hua⟩
    ihave Ha := dataSnapsW_unbornAuth L c g w _ hmf $$ Hsnaps Hua
    imodintro
    iexists d', false, D1
    isplitr; · ipureintro; exact .inl hc
    isplitl [Hout]; · iexact Hout
    isplitl [Hjd Ht1 Ha]
    · unfold dataIdle dataIdleFresh
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; exact hp'
      iexists jd, namesOf V' jd (.except []), blank
      isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
      isplitr; · ipureintro; exact hnI
      iframe Ht1
      ileft; iframe Hjd Ha; ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hmn, hbl, hz'⟩
    isplitl [Hfr Hix HKL]
    · iapply dataCarry_first L L' c cl g hc hft x hxz
      iframe HKL Hfr Hix
    isplitr
    · unfold dataSnapIdleTie; ileft; ipureintro; intro J hJ
      rw [hsd] at hJ
      obtain ⟨jm', h1, -⟩ := lookupH_snap_dir hRok hrd hJ
      rw [eD, hmn] at h1; cases h1
    iexact Hr
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hmem
  have hjm : jm ≠ jd := named_ne_root hw hrd hem
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hem
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (dataClW_jm w jd cd jm cm ss) hK3
  icases bigSepL_take ((List.mem_erase_of_ne hjm).2 (hJm jm hem)) $$ HJs with ⟨Hjm, -⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (namesOf_except_cur' V' jm _) (by rw [eM]; exact ht2) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjm.symm)
      · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hnM : namesIn (namesOf V' jm (.except [])) [go!".touch", go!"snap"] := by
    intro b hb; rw [namesOf_except_cur', eM] at hb; exact hn2 b hb
  rcases hs2 with ⟨hsn0, hbl⟩ | ⟨js, hs, rfl, hsnap, hdb3⟩
  · -- `member/snap` lost: `db` gone
    have hz := hG0 (by
      rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataDbGoneK]
      exact .inr (.inl (by rw [hsn0]; simp)))
    obtain ⟨d', hc, hp', hz'⟩ := first_out_gone hft hz
    ihave HH : iprop(dataH (hG := ⟨G, atCtxD L⟩) c cl g) $$ []
    · iunfold dataH; iframe Hsi Hreg
    have hmf : w = false → DataSub.snapMade (some (jm, cm, ss)) = false := by
      intro hw0
      rcases ss with _ | ⟨js, hs⟩
      · rfl
      exfalso
      have h := (hmk hw0 rfl K hKc jm cm js hs rfl).2
      rw [hsn0] at h; cases h
    icases Hun with ⟨Hout, Hua⟩
    ihave Ha := dataSnapsW_unbornAuth L c g w _ hmf $$ Hsnaps Hua
    imodintro
    iexists d', false, D2 ++ D1
    isplitr; · ipureintro; exact .inl hc
    isplitl [Hout]; · iexact Hout
    isplitl [Hjd Ht1 Hjm Ht2 Ha]
    · unfold dataIdle dataIdleFresh
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; exact hp'
      iexists jd, namesOf V' jd (.except []), blank
      isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
      isplitr; · ipureintro; exact hnI
      iframe Ht1
      iright; iexists jm, namesOf V' jm (.except [])
      isplitr; · ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hmem, namesOf_nil_settled V' hV2 jm _⟩
      unfold dataMemberIdle
      isplitr; · ipureintro; exact hnM
      iframe Ht2
      ileft; iframe Hjd Hjm Ha; ipureintro; exact ⟨by rw [namesOf_except_cur', eM]; exact hsn0, hbl, hz'⟩
    isplitl [Hfr Hix HKL]
    · iapply dataCarry_first L L' c cl g hc hft x hxz
      iframe HKL Hfr Hix
    isplitr
    · unfold dataSnapIdleTie; ileft; ipureintro; intro J hJ
      rw [hsd] at hJ
      obtain ⟨jm', h1, h2⟩ := lookupH_snap_dir hRok hrd hJ
      rw [hem] at h1
      simp only [Option.some.injEq, Node.dir.injEq] at h1
      subst h1
      rw [eM, hsn0] at h2; cases h2
    rw [List.append_assoc]; iexact Hr
  -- `member/snap` kept, at `js`
  have hes : V'.now.entry jm go!"snap" = some (.dir js) := by rw [eM]; exact hsnap
  have hjsd : js ≠ jd := named_ne_root hw hrd hes
  have hjsm : js ≠ jm := by
    intro e; rw [e] at hes; exact hjm (hw.2.2.2.2 _ _ _ _ _ hem hes).1.symm
  have tDs : WalFs.TDesc V'.now jd js := .step jm _ js tDm hes
  have hjsc := dataClW_js w jd cd jm cm js hs
  have eS : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
    hK3 _ hjsc go!"db" (by cases w <;> simp [NameSet.Mem])
  have hKs : ∀ y x X, (y, x, X) ∈ hs.ents → y < n → K y := fun y x X hy hlt => hK2 _ hjsc y x X hy hlt
  have hlkJ := hlk jd jm js hrd hem hes
  have hDdb : ∀ i ∈ D2 ++ (D1 ++ D), V'.now.entry js go!"db" ≠ some (.file i) := by
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact file_ne_of_ne hw (hD2 i h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 i h) (.inl hjsd.symm)
    · exact hD jd hrd i h js _ tDs
  -- the new generation's claims on `member/snap`
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J, %hJ, Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno js hlkJ
  rw [hlkJ] at hJ
  simp only [Option.some.injEq, Node.dir.injEq] at hJ
  subst hJ
  imod dataSnapOpen L' c V' hV2 jd jm js hrd hem hes hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨Hjd, Hjm, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  -- the `db` row
  ihave Hdbs : iprop(|={⊤}=> ∃ (D3 : List Ino) (d' : DataAbs),
      ⌜dataAbsCrash d d' ∧ d'.pend = none ∧
        ∀ x ∈ D3, V'.now.entry js go!"db" = some (.file x)⌝ ∗
      dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) blank d'.db ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D3 ++ (D2 ++ (D1 ++ D))) tt V')
      $$ [Hdb Hr]
  · rcases hdb3 with h0 | ⟨i, hi'⟩
    · have hz := hG0 (by simp only [dataDbGoneK]; exact .inr (.inr h0))
      obtain ⟨d', hc, hp', hz'⟩ := first_out_gone hft hz
      imodintro
      iexists [], d'
      isplitr; · ipureintro; exact ⟨hc, hp', fun x hx => by cases hx⟩
      isplitr
      · unfold dataSnapDbIdle; ileft; ipureintro
        exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, hz'⟩
      rw [List.nil_append]; iexact Hr
    · have hent : V'.now.entry js go!"db" = some (.file i) := by rw [eS]; exact hi'
      ihave Hdbk := dataDbFirstF_atK (hG := ⟨G, atCtxD L⟩) w c g blank jd cd jm cm js hs n Dd K i hKc hmem hsnap hi' $$ Hdb
      icases dbKeepFAt_crashD Q (atCtxD L) (atCtxD L') (D2 ++ (D1 ++ D)) tt V' js blank Dd i hent
          (fun hm => hDdb i hm hent) $$ Hr Hdbk with ⟨Hdbl, Hr⟩
      obtain ⟨d', hc, hp', hdd⟩ := first_out_kept hft
      imodintro
      iexists [i], d'
      isplitr; · ipureintro; exact ⟨hc, hp', fun x hx => by rw [List.mem_singleton.1 hx]; exact hent⟩
      isplitl [Hdbl]
      · unfold dataSnapDbIdle; iright; iexists i
        isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hent
        rw [hdd]; iexact Hdbl
      rw [List.singleton_append]; iexact Hr
  imod Hdbs with ⟨%D3, %d', %hd', Hsdb, Hr⟩
  obtain ⟨hc, hp', hD3⟩ := hd'
  have hDt : ∀ x ∈ D3 ++ (D2 ++ (D1 ++ D)), V'.now.entry js go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD3 x h) (.inr (by decide))
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hjsd.symm)
    · exact hD jd hrd x h js _ tDs
  cases w
  rotate_left
  · -- (window) `member/snap` made, its invariant never allocated: the directory raw from the new generation's claims
    -- alone (the crashed tree names in it only `.touch` and `db`, `dataWinH`), the images' map never left
    -- `compX.unborn` (the body's unset pin refutes every receipt, `dataSnaps_unbornLost` at `false`)
    have eW : ∀ b, V'.now.entry js b = hs.valAfter js K b := fun b =>
      hK3 _ hjsc b (by simp [NameSet.Mem])
    obtain ⟨hWn, -⟩ := hWin rfl K hKc jm cm js hs rfl hmem hsnap
    have hnd : ∀ b, b ≠ go!".touch" → b ≠ go!"db" → V'.now.entry js b = none := by
      intro b h1 h2
      rw [eW b]
      rcases hv : hs.valAfter js K b with _ | v
      · rfl
      · have hb := hWn b (by rw [hv]; rfl)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    icases snapCrash.snapTouch_crash (nec := nec) Q (atCtxD L) (atCtxD L') (D3 ++ (D2 ++ (D1 ++ D))) tt V' js hDt
      $$ Hr with ⟨%D4, -, Hr, Ht3⟩
    imod snapCrash.snapDirRawNA_fresh (atCtxD L') V' hV2 c.R (config.snapDirOf c.dd) js hnd $$ Hraw Hslots Ht3
      with Hna
    -- (D6) the map's authority from `dataUnbornIn` (the window's unset pin quarter refutes a receipt), joined with the
    -- raw directory at the bare image
    icases Hun with ⟨Hout, Hua⟩
    ihave Ha := dataSnapsW_unbornAuth L c g true _ (fun h => by cases h) $$ Hsnaps Hua
    ihave Hna := snapCrash.snapDirRaw_joinNA (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd cl.imgC (fun _ => iprop(False)) $$ Hna Ha
    imodintro
    iexists d', false, D4 ++ (D3 ++ (D2 ++ D1))
    isplitr; · ipureintro; exact .inl hc
    isplitl [Hout]; · iexact Hout
    isplitl [Hjd Ht1 Hjm Ht2 HdbN Hsdb Hna Hcall]
    · unfold dataIdle
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; exact hp'
      iapply dataIdleFresh_made L' c cl _ V' hV2 jd jm js blank hrd hnI hnM $$ Hjd Hjm Ht1 Ht2 Hsp' Hspm Hcall HdbN Hsdb Hna
    isplitl [Hfr Hix HKL]
    · iapply dataCarry_first L L' c cl g hc hft x hxz
      iframe HKL Hfr Hix
    isplitr
    · unfold dataSnapIdleTie; iright; iright; iexists jd, js
      isplitr; · ipureintro; exact hrd
      iexact Hsp'
    simp only [List.append_assoc]; iexact Hr
  -- the snapshot directory's handle, out of the registry
  isimp only [dataSnapsW, dataSnapsB, DataSub.snapMade, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hpin, Htok⟩
  ihave Hsh : iprop(|={⊤}=> snapHandle (hG := ⟨G, atCtxD L⟩) c cl g γk) $$ [Hc1]
  · iinv Hreg with Hrb Hclose
    imod lc_fupd_elim_later $$ Hc1 Hrb with Hrb
    iunfold dataHB at Hrb
    icases Hrb with ⟨Hps, Hpr, Hpk⟩
    iunfold pinSlot at Hps
    icases Hps with (Hn | ⟨%x, #Hpx, #Hsx⟩)
    · iexfalso
      iunfold dataPin at Hpin
      iunfold dataPinNone at Hn
      icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hn with %h
      cases h
    · iunfold dataPin at Hpin Hpx
      icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hpx with %h
      obtain rfl := Option.some.inj h
      imod Hclose $$ [Hpr Hpk] with -
      · inext
        iunfold dataHB
        iframe Hpr Hpk
        iunfold pinSlot
        iright; iexists γk
        iunfold dataPin
        iframe Hpx Hsx
      imodintro; iexact Hsx
  imod Hsh with #Hsh
  -- the snapshot directory's crash
  have hDs : ∀ x ∈ D3 ++ (D2 ++ (D1 ++ D)), ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD3 x h) (.inr (snapDBName_ne_db i).symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hjsd.symm)
    · exact hD jd hrd x h js _ tDs
  ihave Hkeep : iprop(snapDirKeep (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γd
      (dataImgG c cl g) (dataRmG (hG := ⟨G, atCtxD L⟩) c g)) $$ [Htok]
  · iunfold snapHandle at Hsh
    icases Hsh with ⟨%γl, %γh, #Hinv⟩
    iunfold snapDirKeep
    iexists γk, γl, γh
    iframe Hinv Htok
  -- (D11) the one-shot keep from the body's claims (no durable spine before the backend's move)
  ihave Hk := dataKeptOnce L c V' jd jm js cd cm (dataClW false jd cd (some (jm, cm, some (js, hs))))
    (fun x hx => by simp only [dataClW, dataClA, Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_left _ hx) hrd hsd (dataLeftHA_all hH) hlkJ
    $$ Hsi Hcl
  iunfold dataKeptW at Hk
  imod snapCrash.snapDir_crashRaw_at (nec := nec) Q (atCtxD L) (atCtxD L')
      (D3 ++ (D2 ++ (D1 ++ D))) tt V' hV2 c.R js
      (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataImgG c cl g)
      (dataRmG (hG := ⟨G, atCtxD L⟩) c g) (dataRmG (hG := ⟨G, atCtxD L'⟩) c g) none hlkJ hDs hDt
      $$ Hc2 Hkeep Hcr [] [] Hk Hsi Hr Hraw Hslots [] with ⟨%D4, Hkeep', Hr⟩
  · iintro %S #HA !> %j %hj
    unfold dataRmG
    iapply HA $$ %j %hj.1
  · iintro !> %j %Dt H; unfold dataImgG; iexact H
  · unfold snapCrash.reviveG; iempintro
  icases Hun with ⟨Hun, -⟩
  icases dataRaw_unbornRm L' c cl g $$ Hun Hkeep' with ⟨Hkeep', Hout⟩
  imodintro
  iexists d', false, D4 ++ (D3 ++ (D2 ++ D1))
  isplitr; · ipureintro; exact .inl hc
  isplitl [Hout]; · iexact Hout
  isplitl [Hjd Ht1 Hjm Ht2 HdbN Hsdb Hkeep' Hcall]
  · unfold dataIdle
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iapply dataIdleFresh_made L' c cl _ V' hV2 jd jm js blank hrd hnI hnM $$ Hjd Hjm Ht1 Ht2 Hsp' Hspm Hcall HdbN Hsdb Hkeep'
  isplitl [Hfr Hix HKL]
  · iapply dataCarry_first L L' c cl g hc hft x hxz
    iframe HKL Hfr Hix
  isplitr
  · unfold dataSnapIdleTie; iright; iright; iexists jd, js
    isplitr; · ipureintro; exact hrd
    iexact Hsp'
  simp only [List.append_assoc]; iexact Hr

/-- ((b′), d26b 2026-12-11) The crash-mode open's record names the snapshot directory (`dataDbOpened` is `False`
otherwise), so `.opened`'s row is made. -/
theorem dataDbOpened_made (L : GooseLocalGS GF) (c : DataN) (g : DataG) (ms : DataSub) (n : Nat) (i0 : Ino)
    (D : backend.Data) :
    dataDbOpened (hG := ⟨G, atCtxD L⟩) c g ms n i0 D ⊢
      ⌜DataSub.snapMade ms = true⌝ ∗ dataDbOpened (hG := ⟨G, atCtxD L⟩) c g ms n i0 D := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataDbOpened, DataSub.snapMade]
  · iintro H; iexfalso; iexact H
  · iintro H; iexfalso; iexact H
  · iintro H; iframe H

/-- `opened` (ps2-f0e, 2026-12-09): the crash-mode open's record from its commit point to the backend's move. Not hF0e's
content (`memberFirstCrashF0e.law` is `moved`'s); the main tree's counterpart is `dbOpenF_crash` (`DataLeftCrash.lean`,
through `dbStep_false` and `dataLeft0_crash`). Route (A)'s claims as `first`'s (`crashRest_region'` over `dataClA`,
the probes' files `touch_crash`); a crash losing `member`, `member/snap` or the pending name `db` leaves the abstract
`db` empty (the body's `dataGoneTie`); one keeping `db` keeps it at the record's inode (`pendNamed`), and the record's
crash (`dataRec_crash`: `recHandle` at the pinned `(i0, Dd, γo)`, the token `γo`, the body's two credits) leaves the file
at the durable data or the pending commit's, which `dataSnapDbIdle` admits at `blank = true` (as `moved`); the snapshot
directory's crash from its pinned handle (`dataSnap_crash`). -/
theorem dataBody_crash_opened : dataBodyCrashAt (GF := GF) (G := G) .opened := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb Hun
  imod osSharedInv_rootsOk (L := atCtxD L') c.R (E := ⊤) (by simp) $$ Hsi' with %hRok
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, %htie, Hfr, ⟨Hix, -⟩, Hdirs, Hop, Hγ, Hsnaps, Hlive⟩
  obtain ⟨hdbt, hgone, hmk, hfrt, hx1, hx2, hxz⟩ := htie
  have hx : x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc := ⟨hx1, hx2⟩
  -- (D10) the carry's lifecycle clause at a crash outcome of the state at the open
  have hcl : ∀ {d'}, dataAbsCrash d d' → ∃ b', freshTie cl.C d' b' ∧ ∀ k, phaseOk cl.C k b →
      (k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → cl.C.preCreate D) → phaseOk cl.C k b' := fun hc => by
    obtain ⟨b', hb', hk⟩ := freshTie_crashK hfrt hc
    exact ⟨b', hb', fun k h _ => hk k h⟩
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH⟩ := hdirs
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  ihave Hcl := dataClA_claims (atCtxD L) jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R (dataClA jd cd ms) n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, Hcl⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have hKc : ∀ cc ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ cc.ents → y < n → K y := fun cc hc y x X hy hlt => by
    rw [← dataClA_hs jd cd ms] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact hK2 c0 hc0 y x X hy hlt
  have hP := hH K hKc
  have hG0 := hgone K hKc
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (fun x hx => by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClA, hx]) hK3
  obtain ⟨hn1, ht1, hm1⟩ := hP
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
    (by rw [eD]; exact ht1) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  have hnI : namesIn (namesOf V' jd (.except [])) [go!".touch", go!"member"] := by
    intro b hb; rw [namesOf_except_cur', eD] at hb; exact hn1 b hb
  rcases hm1 with ⟨hmn, hbl⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
  · -- `member` lost: refuted, the made row keeps it ((b′), `dataMkDur`)
    icases dataDbOpened_made L c g _ n i0 Dd $$ Hop with ⟨%hsm, -⟩
    exfalso
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · cases hsm
    · cases hsm
    · have h := (hmk K hKc jm cm js hs rfl).1; rw [hmn] at h; cases h
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hmem
  have hjm : jm ≠ jd := named_ne_root hw hrd hem
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hem
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (fun x hx => by
      rcases ss with _ | ⟨js, hs⟩ <;> simp [dataClA, hx]) hK3
  icases bigSepL_take ((List.mem_erase_of_ne hjm).2 (hJm jm hem)) $$ HJs with ⟨Hjm, -⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (namesOf_except_cur' V' jm _) (by rw [eM]; exact ht2) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjm.symm)
      · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hnM : namesIn (namesOf V' jm (.except [])) [go!".touch", go!"snap"] := by
    intro b hb; rw [namesOf_except_cur', eM] at hb; exact hn2 b hb
  rcases hs2 with ⟨hsn0, hbl⟩ | ⟨js, hs, rfl, hsnap, -⟩
  · -- `member/snap` lost: refuted, the made row keeps it ((b′), `dataMkDur`)
    icases dataDbOpened_made L c g _ n i0 Dd $$ Hop with ⟨%hsm, -⟩
    exfalso
    rcases ss with _ | ⟨js, hs⟩
    · cases hsm
    · have h := (hmk K hKc jm cm js hs rfl).2; rw [hsn0] at h; cases h
  -- `member/snap` kept, at `js`
  have hes : V'.now.entry jm go!"snap" = some (.dir js) := by rw [eM]; exact hsnap
  have hjsd : js ≠ jd := named_ne_root hw hrd hes
  have hjsm : js ≠ jm := by
    intro e; rw [e] at hes; exact hjm (hw.2.2.2.2 _ _ _ _ _ hem hes).1.symm
  have tDs : WalFs.TDesc V'.now jd js := .step jm _ js tDm hes
  have hjsc : (js, NameSet.only [go!"db"], hs) ∈ (dataClA jd cd (some (jm, cm, some (js, hs)))).map (·.1) := by
    simp [dataClA]
  have eS : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
    hK3 _ hjsc go!"db" (by simp [NameSet.Mem])
  have hKs : ∀ y x X, (y, x, X) ∈ hs.ents → y < n → K y := fun y x X hy hlt => hK2 _ hjsc y x X hy hlt
  have hlkJ := hlk jd jm js hrd hem hes
  have hDdb : ∀ i ∈ D2 ++ (D1 ++ D), V'.now.entry js go!"db" ≠ some (.file i) := by
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact file_ne_of_ne hw (hD2 i h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 i h) (.inl hjsd.symm)
    · exact hD jd hrd i h js _ tDs
  -- the opened `db`: the name pending at the record's inode
  isimp only [dataDbOpened] at Hop
  icases Hop with ⟨%hop, %γo, #Hpin, Htok, Hl1, Hl2, -⟩
  have hpn := hop.2 K hKs
  -- the new generation's claims on `member/snap`
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J, %hJ, Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno js hlkJ
  rw [hlkJ] at hJ
  simp only [Option.some.injEq, Node.dir.injEq] at hJ
  subst hJ
  imod dataSnapOpen L' c V' hV2 jd jm js hrd hem hes hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨Hjd, Hjm, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  -- the `db` name and the record
  ihave Hdbs : iprop(|={⊤}=> ∃ (D3 : List Ino) (d' : DataAbs),
      ⌜dataAbsCrashP .opened d d' ∧ d'.pend = none ∧
        (∀ y ∈ D3, V'.now.entry js go!"db" = some (.file y)) ∧
        (∃ b', freshTie cl.C d' b' ∧ ∀ k, phaseOk cl.C k b →
          (k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → cl.C.preCreate D) → phaseOk cl.C k b') ∧
        (∀ D, d'.db = some D → x ≤ cl.idx D) ∧ (d'.db = none → x ≤ cl.idx ∅)⌝ ∗
      dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) true d'.db ∗ dataKBLeft cl d' ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D3 ++ (D2 ++ (D1 ++ D))) tt V')
      $$ [Hr Hc1 Hl1 Hl2 Htok Hγ Hlive]
  · rcases hpn with h0 | hf0
    · have hz := hG0 (by simp only [dataDbGoneK]; exact .inr (.inr h0))
      obtain ⟨d', hc, hp', hz'⟩ := out_gone hz
      imod dataRec_crashKB L c cl g i0 Dd γo g.o $$ Hc1 Hl1 Hl2 Hcr HH Hpin Htok Hlive with Hko
      imodintro
      iexists [], d'
      isplitr
      · ipureintro
        exact ⟨.inl hc, hp', (fun y hy => by cases hy), hcl hc, tie_floor hdbt hx hc,
          fun h => absurd h (tie_none hdbt hc)⟩
      isplitr
      · unfold dataSnapDbIdle; ileft; ipureintro
        exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, hz'⟩
      isplitl [Hko]; · iapply dataKBLeft_gone cl hz' $$ Hko
      rw [List.nil_append]; iexact Hr
    · have hent : V'.now.entry js go!"db" = some (.file i0) := by rw [eS]; exact hf0
      have hi0 : i0 ∉ D2 ++ (D1 ++ D) := fun hm => hDdb i0 hm hent
      ihave Hγ : iprop(ghostVar (GF := GF) g.o.γdt (1 : Qp).half (x, Dl)) $$ [Hγ]
      · simp only [DataG.o]; iexact Hγ
      imod dataRec_crash Q L L' (D2 ++ (D1 ++ D)) tt V' c cl g g.o i0 js Dd x Dl γo hQ nec hent hi0
        $$ Hc1 Hl1 Hl2 Hcr HH Hpin Htok Hγ Hlive Hr with ⟨%D', %hD', Hfile, HKc, Hr⟩
      -- (D10) the outcome at the payload's backend (`none` for an empty one)
      obtain ⟨d', hdb', hp'⟩ : ∃ d' : DataAbs, d'.db = dbAt D' ∧
          d'.pend = none :=
        ⟨{ d with db := dbAt D', pend := none }, rfl, rfl⟩
      imodintro
      iexists [i0], d'
      isplitr
      · ipureintro
        exact ⟨.inr ⟨rfl, hp'⟩, hp', fun y hy => by rw [List.mem_singleton.1 hy]; exact hent,
          freshTie_pay hdbt hfrt hD'.2 hdb' hp', fun _ _ => by rw [hxz]; exact Nat.zero_le _,
          fun _ => by rw [hxz]; exact Nat.zero_le _⟩
      isplitl [Hfile]
      · unfold dataSnapDbIdle; iright; iexists i0
        isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hent
        have hgd : (dbAt D').getD ∅ = D' := dbAt_getD D'
        rw [hdb', hgd]
        unfold bbolt.fileHoldsMDurCI
        icases Hfile with (Hf | ⟨%h0, Hf⟩)
        · iright; unfold dataDbLeftAt; iright
          isplitr; · ipureintro; rfl
          iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L'⟩) i0 D' $$ Hf
        · ileft; iframe Hf; ipureintro; exact h0
      isplitl [HKc]
      · by_cases hz : D' = ∅
        · iapply dataKBLeft_gone cl (by rw [hdb', dbAt_getD]; exact hz); iapply cl.KBdrop _ _ $$ HKc
        · iapply dataKBLeft_some cl (by rw [hdb', dbAt_of_ne hz]) $$ HKc
      rw [List.singleton_append]; iexact Hr
  imod Hdbs with ⟨%D3, %d', %hd', Hsdb, HKL, Hr⟩
  obtain ⟨hc, hp', hD3, hcl', hxf1, hxf0⟩ := hd'
  -- the snapshot directory's crash
  have hDs : ∀ y ∈ D3 ++ (D2 ++ (D1 ++ D)), ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file y) := by
    intro y hy i
    rcases List.mem_append.1 hy with h | h
    · exact file_ne_of_ne hw (hD3 y h) (.inr (snapDBName_ne_db i).symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 y h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 y h) (.inl hjsd.symm)
    · exact hD jd hrd y h js _ tDs
  have hDt : ∀ y ∈ D3 ++ (D2 ++ (D1 ++ D)), V'.now.entry js go!".touch" ≠ some (.file y) := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact file_ne_of_ne hw (hD3 y h) (.inr (by decide))
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 y h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 y h) (.inl hjsd.symm)
    · exact hD jd hrd y h js _ tDs
  ihave Hkept := dataKeptOnce L c V' jd jm js cd cm (dataClA jd cd (some (jm, cm, some (js, hs))))
    (fun x hx => by simp only [dataClA]; exact List.mem_append_left _ hx) hrd hsd (dataLeftHA_all hH) hlkJ
    $$ Hsi Hcl
  icases Hun with ⟨Hun, -⟩
  imod dataSnap_crashU Q L L' (D3 ++ (D2 ++ (D1 ++ D))) tt V' c cl g js nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hun with ⟨%D4, Hkeep', Hout, Hr⟩
  imodintro
  iexists d', false, D4 ++ (D3 ++ (D2 ++ D1))
  isplitr; · ipureintro; exact hc
  isplitl [Hout]; · iexact Hout
  isplitl [Hjd Ht1 Hjm Ht2 HdbN Hsdb Hkeep' Hcall]
  · unfold dataIdle
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iapply dataIdleFresh_made L' c cl _ V' hV2 jd jm js true hrd hnI hnM $$ Hjd Hjm Ht1 Ht2 Hsp' Hspm Hcall HdbN Hsdb Hkeep'
  isplitl [Hfr Hix HKL]
  · iapply dataCarry_freshP L L' c cl hcl' x hxf1 hxf0 hxz
    isplitl [HKL]; · iexact HKL
    iframe Hfr Hix
  isplitr
  · unfold dataSnapIdleTie; iright; iright; iexists jd, js
    isplitr; · ipureintro; exact hrd
    iexact Hsp'
  simp only [List.append_assoc]; iexact Hr

/-- `moved`: the backend keep's crash over `cmtInvKc` (`bkHandle` at the pinned `(γt, i0)`), the name `db`
(`dataDbName`), the spine. -/
theorem dataBody_crash_moved : dataBodyCrashAt (GF := GF) (G := G) .moved := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb Hun
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, %htie, Hfr, ⟨Hix, -⟩, Hdirs, Hsp, Hdn,
    Hbo, -, Hγ, Hsnaps, Hlive⟩
  obtain ⟨hdbt, hfrt, hx1, hx2, hxz⟩ := htie
  have hx : x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc := ⟨hx1, hx2⟩
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH⟩ := hdirs
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jmw, h1, h2⟩ := walk_two hwk
  -- the directories' claims
  ihave Hcl := dataClM_claims (atCtxD L) jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R (dataClM jd cd ms) n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (fun x hx => by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClM, hx]) hK3
  have hKd : ∀ h ∈ cd.hs, ∀ y e E, (y, e, E) ∈ h.ents → (K y ↔ (K y ∨ y < n)) := by
    intro h hh y e E hy
    refine ⟨Or.inl, fun h' => h'.elim id (fun hlt => ?_)⟩
    rw [← dirClL_hs jd cd] at hh
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hh
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hc0
    exact hK2 _ (List.mem_map.2 ⟨x0, by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClM, hx0], rfl⟩) y e E hy hlt
  have hP := hH (fun y => K y ∨ y < n) (fun _ _ _ _ _ _ hlt => Or.inr hlt)
  have eD' : ∀ b, V'.now.entry jd b = cd.val jd (fun y => K y ∨ y < n) b :=
    fun b => (eD b).trans (dirCl_val_congrK cd hKd b)
  obtain ⟨hn1, ht1, hm1⟩ := hP
  rcases hm1 with ⟨hmn, -⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
  · rw [← eD', h1] at hmn; cases hmn
  have h1' : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD']; exact hmem
  have hjw : jmw = jm := by rw [h1] at h1'; cases h1'; rfl
  rw [hjw] at h2
  have hjm : jm ≠ jd := named_ne_root hw hrd h1'
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1'
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (fun x hx => by simp [dataClM, hx]) hK3
  have hKm : ∀ h ∈ cm.hs, ∀ y e E, (y, e, E) ∈ h.ents → (K y ↔ (K y ∨ y < n)) := by
    intro h hh y e E hy
    refine ⟨Or.inl, fun h' => h'.elim id (fun hlt => ?_)⟩
    rw [← dirClL_hs jm cm] at hh
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hh
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hc0
    exact hK2 _ (List.mem_map.2 ⟨x0, by simp [dataClM, hx0], rfl⟩) y e E hy hlt
  have eM' : ∀ b, V'.now.entry jm b = cm.val jm (fun y => K y ∨ y < n) b :=
    fun b => (eM b).trans (dirCl_val_congrK cm hKm b)
  rcases hs2 with ⟨hsn0, -⟩ | ⟨js, hs, rfl, -, -⟩
  · rw [← eM', h2] at hsn0; cases hsn0
  have hJd : J ≠ jd := named_ne_root hw hrd h2 |>.symm |>.symm
  have hJm : J ≠ jm := by
    intro e; rw [e] at h2; exact hjm (hw.2.2.2.2 _ _ _ _ _ h1' h2).1.symm
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the probes
  obtain ⟨hjd, hJm'⟩ := hJs jd hrd
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
    (by rw [eD']; exact ht1) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  have hnI : namesIn (namesOf V' jd (.except [])) [go!".touch", go!"member"] := by
    intro b hb; rw [namesOf_except_cur', eD'] at hb; exact hn1 b hb
  icases bigSepL_take ((List.mem_erase_of_ne hjm).2 (hJm' jm h1')) $$ HJs with ⟨Hjm, -⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (namesOf_except_cur' V' jm _) (by rw [eM']; exact ht2) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjm.symm)
      · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hnM : namesIn (namesOf V' jm (.except [])) [go!".touch", go!"snap"] := by
    intro b hb; rw [namesOf_except_cur', eM'] at hb; exact hn2 b hb
  -- the name `db` and the backend file
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataDbName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') (D2 ++ (D1 ++ D)) tt V' c.R J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed i0) ⊤ (by simp) $$ Hsi Hr Hn Hnc with ⟨%hdb, Hr, -⟩
  unfold durNamed at hdb
  have hi0 : i0 ∉ D2 ++ (D1 ++ D) := by
    intro hm
    rcases List.mem_append.1 hm with h | h
    · exact file_ne_of_ne hw (hD2 i0 h) (.inl hJm.symm) hdb
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 i0 h) (.inl hJd.symm) hdb
    · exact hD jd hrd i0 h J _ tDJ hdb
  ihave Hγ : iprop(ghostVar (GF := GF) g.o.γdt (1 : Qp).half (x, Dl)) $$ [Hγ]
  · simp only [DataG.o]; iexact Hγ
  imod dataBk_crash Q L L' (D2 ++ (D1 ++ D)) tt V' c cl g g.o i0 J x Dl hQ nec hdb hi0 $$ Hc1 Hcr HH Hbo Hγ Hlive Hr
    with ⟨%D', %hD', Hfile, HKc, Hr⟩
  -- (D10) the outcome at the payload's backend (`none` for an empty one)
  obtain ⟨d', hdb', hp'⟩ : ∃ d' : DataAbs, d'.db = dbAt D' ∧
      d'.pend = none :=
    ⟨{ d with db := dbAt D', pend := none }, rfl, rfl⟩
  -- the snapshot directory
  have hlkJ := hlk jd jm J hrd h1' h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1' h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨Hjd, Hjm, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  have hDs : ∀ x ∈ i0 :: (D2 ++ (D1 ++ D)), ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hJm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hJd.symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0 :: (D2 ++ (D1 ++ D)), V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hJm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hJd.symm)
    · exact hD jd hrd x h J _ tDJ
  isimp only [DataPh.preMove, Bool.false_eq_true, ↓reduceIte] at Hkept
  ihave Hkept := dataKeptW_of_kept L c V' nec $$ Hkept
  icases Hun with ⟨Hun, -⟩
  imod dataSnap_crashU Q L L' (i0 :: (D2 ++ (D1 ++ D))) tt V' c cl g J nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hun with ⟨%D4, Hkeep', Hout, Hr⟩
  imodintro
  iexists d', false, D4 ++ (i0 :: (D2 ++ D1))
  isplitr; · ipureintro; exact .inr ⟨rfl, hp'⟩
  isplitl [Hout]; · iexact Hout
  isplitl [Hjd Ht1 Hjm Ht2 HdbN Hfile Hkeep' Hcall]
  · unfold dataIdle
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iapply dataIdleFresh_made L' c cl _ V' hV2 jd jm J true hrd hnI hnM $$ Hjd Hjm Ht1 Ht2 Hsp' Hspm Hcall HdbN [Hfile] Hkeep'
    unfold dataSnapDbIdle
    iright; iexists i0
    isplitr; · ipureintro; rw [namesOf_cur_mem V' J _ _ (by simp [NameSet.Mem])]; exact hdb
    have hgd : (dbAt D').getD ∅ = D' := dbAt_getD D'
    rw [hdb', hgd]
    unfold bbolt.fileHoldsMDurCI
    icases Hfile with (Hf | ⟨%h0, Hf⟩)
    · iright; unfold dataDbLeftAt; iright
      isplitr; · ipureintro; rfl
      iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L'⟩) i0 D' $$ Hf
    · ileft; iframe Hf; ipureintro; exact h0
  isplitl [Hfr Hix HKc]
  · iapply dataCarry_freshP L L' c cl (freshTie_pay hdbt hfrt hD'.2 hdb' hp') x
      (fun _ _ => by rw [hxz]; exact Nat.zero_le _) (fun _ => by rw [hxz]; exact Nat.zero_le _) hxz
    isplitl [HKc]
    · by_cases hz : D' = ∅
      · iapply dataKBLeft_gone cl (by rw [hdb', dbAt_getD]; exact hz); iapply cl.KBdrop _ _ $$ HKc
      · iapply dataKBLeft_some cl (by rw [hdb', dbAt_of_ne hz]) $$ HKc
    iframe Hfr Hix
  isplitr
  · unfold dataSnapIdleTie; iright; iright; iexists jd, J
    isplitr; · ipureintro; exact hrd
    iexact Hsp'
  simp only [List.append_assoc, List.cons_append]; iexact Hr

/-- `run o`: as `moved` at `o = true`; at `o = false` the closed file (`fileHoldsMDurS_crash`). -/
theorem dataBody_crash_run (o : Bool) : dataBodyCrashAt (GF := GF) (G := G) (.run o) := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb -
  icases Hb with ⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %htie, Hborn, Hix, Hsp, Hdn, Hbk, Hγ, Hsnaps, Hlive⟩
  obtain ⟨hdbt, hrd, hx1, hx2, hlvl, hlvc⟩ := htie
  have hx : x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc := ⟨hx1, hx2⟩
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the name `db` and the backend file
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataDbName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D tt V' c.R J go!"db" (DFrac.own (1 : Qp).half) h (durNamed i0) ⊤ (by simp)
    $$ Hsi Hr Hn Hnc with ⟨%hdb, Hr, -⟩
  unfold durNamed at hdb
  have hi0 : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
  ihave Hfile : iprop(|={⊤}=> ∃ D' : backend.Data, ⌜x ≤ cl.idx D' ∧ dbLive D'⌝ ∗ dataBkLeft L' i0 D' ∗ cl.KBc0 D' D' ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: D) tt V') $$ [Hbk Hγ Hlive Hr Hc1]
  · cases o
    · isimp only [dataBkRun, Bool.false_eq_true, ↓reduceIte] at Hbk
      icases Hbk with ⟨-, Hcl⟩
      iunfold dataBkClosed at Hcl
      icases Hcl with ⟨Hf, HKs⟩
      -- (#92 D28 (1) C5) the keyed payload or the unkeyed one: the carry takes it unkeyed
      ihave HK : iprop(cl.KBc0 Dl Dl) $$ [Hlive HKs]
      · icases HKs with (⟨HK, -⟩ | HK)
        · ihave ⟨-, -, HK, -⟩ := dataKB_live (hG := ⟨G, atCtxD L⟩) no cl Dl Dl $$ [Hlive HK]
          · iframe Hlive HK
          iapply cl.KBc_0 Dl Dl $$ HK
        · iunfold dataKBun at HK
          icases HK with ⟨-, HK, -, -⟩
          iexact HK
      ihave Hf := bbolt.fileHoldsMDurS_dur (hG := ⟨G, atCtxD L⟩) i0 Dl $$ Hf
      icases fileHoldsMDurS_crash Q (atCtxD L) (atCtxD L') D tt V' i0 hi0 ⟨J, go!"db", hdb⟩ Dl $$ Hr Hf
        with ⟨Hf, Hr⟩
      imodintro
      iexists Dl
      isplitr; · ipureintro; exact ⟨hx1, hlvl⟩
      iframe Hr HK
      unfold dataBkLeft; ileft; iexact Hf
    · isimp only [dataBkRun, ↓reduceIte] at Hbk
      imod dataBk_crash Q L L' D tt V' c cl g no i0 J x Dl hQ nec hdb hi0 $$ Hc1 Hcr HH Hbk Hγ Hlive Hr
        with ⟨%D', %hD', Hf, HK, Hr⟩
      ihave HK := cl.KBc_0 D' D' $$ HK
      imodintro
      iexists D'
      isplitr; · ipureintro; exact ⟨hD'.1, hD'.2 hlvl⟩
      iframe Hr HK
      unfold dataBkLeft; iright; iexact Hf
  imod Hfile with ⟨%D', %hD', Hfile, HKc, Hr⟩
  -- (D10) the outcome at the payload's backend
  obtain ⟨d', hdd, hp'⟩ : ∃ d' : DataAbs, d'.db = some D' ∧ d'.pend = none :=
    ⟨{ d with db := some D', pend := none }, rfl, rfl⟩
  -- the snapshot directory
  have hlkJ := hlk jd jm J hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  have hjm' : jm ≠ jd := named_ne_root hw hrd h1
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjm').2 (hJm jm h1)) $$ HJs with ⟨Hjm, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨-, -, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  have hDs : ∀ x ∈ i0 :: D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0 :: D, V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    · exact hD jd hrd x h J _ tDJ
  isimp only [DataPh.preMove, Bool.false_eq_true, ↓reduceIte] at Hkept
  ihave Hkept := dataKeptW_of_kept L c V' nec $$ Hkept
  -- (#92 d4 M′ C3) what the take left: a revival kit and the removal facts' weakening (no committed record here)
  imod dataFloor_crashK Q L L' (i0 :: D) tt V' c cl g x noRec $$ Hsi Hr Hix with ⟨Hr, Hix, Hfl⟩
  icases Hfl with (⟨%ko, Hkit, HW⟩ | ⟨%x0', %j', %Js', %Dj', %n', -, Hrc, -⟩)
  rotate_left
  · unfold noRec; iexfalso; iexact Hrc
  imod dataSnap_crash Q L L' (i0 :: D) tt V' c cl g J ko nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hkit HW with ⟨%D4, Hkeep', Hr⟩
  -- the new generation's name `db`
  imod dataDbNameFresh L' V' hV2 J i0 hdb hfs $$ HdbN with Hdn'
  imodintro
  iexists d', true, D4 ++ [i0]
  isplitr; · ipureintro; exact .inr ⟨rfl, hp'⟩
  isplitl []; · iempintro
  isplitl [Hsp' Hdn' Hcall Hfile Hkeep']
  · unfold dataIdle dataIdleBorn
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iexists jd, J, i0, D'
    isplitr; · ipureintro; exact ⟨hrd, hdd⟩
    iframe Hsp' Hdn' Hcall Hfile Hkeep'
  isplitl [Hborn HKc Hix]
  · iapply dataCarry_born0 L L' c cl hdd hD'.2 x (fun D h => by rw [hdd] at h; cases h; exact hD'.1)
    iframe Hborn HKc Hix
  isplitr
  · unfold dataSnapIdleTie; iright; ileft; ipureintro; rfl
  simp only [List.append_assoc, List.singleton_append]; iexact Hr

/-- (D5) `ropen`: as `run true`, the open's record's crash (`dataRec_crash`, keeping the payload) in place of the commit
invariant's. -/
theorem dataBody_crash_ropen (γo : GName) (n : DataO) : dataBodyCrashAt (GF := GF) (G := G) (.ropen γo n) := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb -
  icases Hb with ⟨%jd, %J, %i0, %Dl, %Dc, %x, %htie, Hborn, Hix, Hsp, Hdn, Hbk, Hγ, Hsnaps, Hlive⟩
  obtain ⟨hdbt, hrd, hx1, hx2, hlvl, hlvc⟩ := htie
  have hx : x ≤ cl.idx Dl ∧ x ≤ cl.idx Dc := ⟨hx1, hx2⟩
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the name `db` and the backend file
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataDbName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D tt V' c.R J go!"db" (DFrac.own (1 : Qp).half) h (durNamed i0) ⊤ (by simp)
    $$ Hsi Hr Hn Hnc with ⟨%hdb, Hr, -⟩
  unfold durNamed at hdb
  have hi0 : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
  ihave Hfile : iprop(|={⊤}=> ∃ D' : backend.Data, ⌜x ≤ cl.idx D' ∧ dbLive D'⌝ ∗ dataBkLeft L' i0 D' ∗ cl.KBc D' D' ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: D) tt V') $$ [Hbk Hγ Hlive Hr Hc1]
  · iunfold dataBkROpen at Hbk
    icases Hbk with ⟨%Dd, #Hpin, Htok, Hl1, Hl2⟩
    imod dataRec_crash Q L L' D tt V' c cl g n i0 J Dd x Dl γo hQ nec hdb hi0
        $$ Hc1 Hl1 Hl2 Hcr HH Hpin Htok Hγ Hlive Hr with ⟨%D', %hD', Hf, HK, Hr⟩
    imodintro
    iexists D'
    isplitr; · ipureintro; exact ⟨hD'.1, hD'.2 hlvl⟩
    iframe Hr HK
    unfold dataBkLeft; iright; iexact Hf
  imod Hfile with ⟨%D', %hD', Hfile, HKc, Hr⟩
  -- (D10) the outcome at the payload's backend
  obtain ⟨d', hdd, hp'⟩ : ∃ d' : DataAbs, d'.db = some D' ∧ d'.pend = none :=
    ⟨{ d with db := some D', pend := none }, rfl, rfl⟩
  -- the snapshot directory
  have hlkJ := hlk jd jm J hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  have hjm' : jm ≠ jd := named_ne_root hw hrd h1
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjm').2 (hJm jm h1)) $$ HJs with ⟨Hjm, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨-, -, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  have hDs : ∀ x ∈ i0 :: D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0 :: D, V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    · exact hD jd hrd x h J _ tDJ
  isimp only [DataPh.preMove, Bool.false_eq_true, ↓reduceIte] at Hkept
  ihave Hkept := dataKeptW_of_kept L c V' nec $$ Hkept
  -- (#92 d4 M′ C3) what the take left: a revival kit and the removal facts' weakening (no committed record here)
  imod dataFloor_crashK Q L L' (i0 :: D) tt V' c cl g x noRec $$ Hsi Hr Hix with ⟨Hr, Hix, Hfl⟩
  icases Hfl with (⟨%ko, Hkit, HW⟩ | ⟨%x0', %j', %Js', %Dj', %n', -, Hrc, -⟩)
  rotate_left
  · unfold noRec; iexfalso; iexact Hrc
  imod dataSnap_crash Q L L' (i0 :: D) tt V' c cl g J ko nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hkit HW with ⟨%D4, Hkeep', Hr⟩
  -- the new generation's name `db`
  imod dataDbNameFresh L' V' hV2 J i0 hdb hfs $$ HdbN with Hdn'
  imodintro
  iexists d', true, D4 ++ [i0]
  isplitr; · ipureintro; exact .inr ⟨rfl, hp'⟩
  isplitl []; · iempintro
  isplitl [Hsp' Hdn' Hcall Hfile Hkeep']
  · unfold dataIdle dataIdleBorn
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iexists jd, J, i0, D'
    isplitr; · ipureintro; exact ⟨hrd, hdd⟩
    iframe Hsp' Hdn' Hcall Hfile Hkeep'
  isplitl [Hborn HKc Hix]
  · iapply dataCarry_born L L' c cl hdd hD'.2 x (fun D h => by rw [hdd] at h; cases h; exact hD'.1)
    iframe Hborn HKc Hix
  isplitr
  · unfold dataSnapIdleTie; iright; ileft; ipureintro; rfl
  simp only [List.append_assoc, List.singleton_append]; iexact Hr

/-- (D5) `ren j`: the recovery's rename; the name `db`'s promise (`durOldNew`) leaves the old file or the image's, each
settled (`fileHoldsMDurC_crash`), at the abstract outcome keeping the old `db` or taking the pending one, the payload
read there (`KBat`); then as `run`'s (`bkRenRow_crash`'s steps over the component's rows). -/
theorem dataBody_crash_ren (j : w64) : dataBodyCrashAt (GF := GF) (G := G) (.ren j) := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb -
  icases Hb with ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %htie, Hborn, Hix, Hsp, Hdn, Hf0, Hfs, HK, Hsnaps, -⟩
  obtain ⟨hdn, hds, hrd, hxn, hxs, hka, hkb, hlvn, hlvs⟩ := htie
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the name `db`: the old file or the new
  iunfold dataRenNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataRenName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc, %h0, %cd, %hh0, #Hnc0⟩
  obtain ⟨hh, hcd, hwd⟩ := hh0
  subst hh
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D tt V' c.R J go!"db" (DFrac.own (1 : Qp).half) (h0.log xr er cd)
    (durOldNew i0 is) ⊤ (by simp) $$ Hsi Hr Hn Hnc with ⟨%hdb0, Hr, Hn⟩
  -- (#92 d4 M′ C3) what the take left: a revival kit, or the lent rename's committed record
  imod dataFloor_crashK Q L L' D tt V' c cl g x _ $$ Hsi Hr Hix with ⟨Hr, Hix, Hfl⟩
  ihave Hfile : iprop(|={⊤}=> ∃ (i' : Ino) (D' : backend.Data) (d' : DataAbs) (x' : Nat)
      (ko : Option (w64 × backend.Data)),
      ⌜V'.now.entry J go!"db" = some (.file i') ∧ dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db = some D' ∧
        x' ≤ cl.idx D' ∧ (D' = Ka ∨ D' = Kb) ∧ dbLive D'⌝ ∗
      bbolt.fileHoldsMDurC (hG := ⟨G, atCtxD L'⟩) i' D' ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i' :: D) tt V' ∗
      dataFloorA (GF := GF) c x' ∗
      snapCrash.reviveG (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) V'
        (dataImgG c cl g) ko ∗ dataRmW L c g ko) $$ [Hf0 Hfs Hr Hix Hfl Hn]
  · icases Hfl with (⟨%ko, Hkit, HW⟩ | ⟨%x0', %j', %Js, %Dm, %nr, Hm, Hrc, Hreg, #Hlbn⟩)
    · -- no committed record: `db` read alone
      rcases hdb0 with hdb | hdb
      · have hi : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
        icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D tt V' i0 hi ⟨J, go!"db", hdb⟩ Dn $$ Hr Hf0
          with ⟨Hf', Hr⟩
        imodintro
        iexists i0, Dn, { d with pend := none }, x, ko
        iframe Hf' Hr Hix Hkit HW
        ipureintro
        exact ⟨hdb, .inl rfl, rfl, hdn, hxn, hka, hlvn⟩
      · have hi : is ∉ D := fun hm => hD jd hrd is hm J _ tDJ hdb
        icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D tt V' is hi ⟨J, go!"db", hdb⟩ Ds $$ Hr Hfs
          with ⟨Hf', Hr⟩
        imodintro
        iexists is, Ds, { d with db := some Ds, pend := none }, x, ko
        iframe Hf' Hr Hix Hkit HW
        ipureintro
        exact ⟨hdb, .inr ⟨Ds, hds, rfl⟩, rfl, rfl, hxs, hkb, hlvs⟩
    · -- the lent rename committed: one region over its two names
      imod dataRen_pairCrash Q L L' D tt V' c cl g j is i0 Ds xr er j' Js J h0 cd hcd hwd $$ Hsi Hr Hrc Hn Hnc0
        with ⟨Hr, %hjr, %hpair, ⟨%hs, Hp, Hns⟩, #Himg⟩
      obtain ⟨hjj, hjD⟩ := hjr
      subst hjj
      rcases hpair with ⟨hsrc, hdb⟩ | ⟨-, hdb⟩
      · -- lost: `db` the old file; the image's file back at `<j>.snap.db`, revived
        have hi : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
        icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D tt V' i0 hi ⟨J, go!"db", hdb⟩ Dn $$ Hr Hf0
          with ⟨Hf', Hr⟩
        ihave Hfs := bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L⟩) $$ Hfs
        imodintro
        iexists i0, Dn, { d with pend := none }, x, some (j', Ds)
        iframe Hf' Hr Hix
        isplitr
        · ipureintro
          exact ⟨hdb, .inl rfl, rfl, hdn, hxn, hka, hlvn⟩
        isplitl [Hp Hns Hfs]
        · unfold snapCrash.reviveG
          iexists Js, DFrac.discard, hs, is
          iframe Hp Hns Hfs Himg
          ipureintro; exact hsrc
        iapply dataRmW_rev L c g x0' nr j' Js Dm (some j') (some (j', Ds)) (.inr rfl) $$ Hm Hreg Hlbn
        ileft; ipureintro; simp [snapCrash.kidx]
      · -- kept: `db` the image's file; the floor raised to `j`, the removal counter to `j + 1`
        have hi : is ∉ D := fun hm => hD jd hrd is hm J _ tDJ hdb
        icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D tt V' is hi ⟨J, go!"db", hdb⟩ Ds $$ Hr Hfs
          with ⟨Hf', Hr⟩
        iunfold dataFloorA at Hix
        icases Hix with ⟨Hx, %n, Hrm, %hn⟩
        imod mono_nat_own_update (γ := c.γix) (max x (uint.nat j')) (Nat.le_max_left _ _) $$ Hx with ⟨Hx, -⟩
        imod mono_nat_own_update (γ := c.γrm) (max n (uint.nat j' + 1)) (Nat.le_max_left _ _) $$ Hrm
          with ⟨Hrm, #Hlb⟩
        ihave #Hlbj := monoNatLbOwn_le (γ := c.γrm) (uint.nat j' + 1) (Nat.le_max_right _ _) $$ Hlb
        imodintro
        iexists is, Ds, { d with db := some Ds, pend := none }, max x (uint.nat j'), none
        iframe Hf' Hr
        isplitr
        · ipureintro
          exact ⟨hdb, .inr ⟨Ds, hds, rfl⟩, rfl, rfl, Nat.max_le.2 ⟨hxs, hjD⟩, hkb, hlvs⟩
        isplitl [Hx Hrm]
        · unfold dataFloorA
          iframe Hx
          iexists max n (uint.nat j' + 1)
          iframe Hrm
          ipureintro; omega
        isplitr
        · unfold snapCrash.reviveG; iempintro
        iapply dataRmW_rev L c g x0' nr j' Js Dm (some j') none (.inr rfl) $$ Hm Hreg Hlbn
        iright; iexact Hlbj
  imod Hfile with ⟨%i0', %D', %d', %x', %ko, %hfo, Hfile, Hr, Hix, Hkit, HW⟩
  obtain ⟨hdb, hc, hp', hdd, hxD, hK, hlD⟩ := hfo
  ihave HKc := cl.KBat Ka Kb D' hK $$ HK
  ihave Hfile : iprop(dataBkLeft L' i0' D') $$ [Hfile]
  · unfold dataBkLeft; ileft; iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L'⟩) $$ Hfile
  -- the snapshot directory
  have hlkJ := hlk jd jm J hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  have hjm' : jm ≠ jd := named_ne_root hw hrd h1
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjm').2 (hJm jm h1)) $$ HJs with ⟨Hjm, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨-, -, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  have hDs : ∀ x ∈ i0' :: D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0' :: D, V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    · exact hD jd hrd x h J _ tDJ
  isimp only [DataPh.preMove, Bool.false_eq_true, ↓reduceIte] at Hkept
  ihave Hkept := dataKeptW_of_kept L c V' nec $$ Hkept
  imod dataSnap_crash Q L L' (i0' :: D) tt V' c cl g J ko nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hkit HW with ⟨%D4, Hkeep', Hr⟩
  -- the new generation's name `db`
  imod dataDbNameFresh L' V' hV2 J i0' hdb hfs $$ HdbN with Hdn'
  imodintro
  iexists d', true, D4 ++ [i0']
  isplitr; · ipureintro; exact .inl hc
  isplitl []; · iempintro
  isplitl [Hsp' Hdn' Hcall Hfile Hkeep']
  · unfold dataIdle dataIdleBorn
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iexists jd, J, i0', D'
    isplitr; · ipureintro; exact ⟨hrd, hdd⟩
    iframe Hsp' Hdn' Hcall Hfile Hkeep'
  isplitl [Hborn HKc Hix]
  · iapply dataCarry_born L L' c cl hdd hlD x' (fun D0 h0 => by rw [hdd] at h0; cases h0; exact hxD)
    iframe Hborn HKc Hix
  isplitr
  · unfold dataSnapIdleTie; iright; ileft; ipureintro; rfl
  simp only [List.append_assoc, List.singleton_append]; iexact Hr

/-- (liveinst T1, D-T1.2) `live j true`: as `run false`'s, a closed, settled file (the image `is`, named here `i0`) at
the new open's names `m`, its payload read with `dataKB_live`. -/
theorem dataBody_crash_live_dur (j : w64) (m : DataO) : dataBodyCrashAt (GF := GF) (G := G) (.live j true m) := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb -
  icases Hb with ⟨%jd, %J, %i0, %Dl, %x, %htie, Hborn, Hix, Hsp, Hdn, Hf, HK, Hγ, Hlive, Hsnaps⟩
  obtain ⟨hdb0, -, hrd, hx1, hlvl⟩ := htie
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the name `db` and the backend file
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataDbName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D tt V' c.R J go!"db" (DFrac.own (1 : Qp).half) h (durNamed i0) ⊤ (by simp)
    $$ Hsi Hr Hn Hnc with ⟨%hdb, Hr, -⟩
  unfold durNamed at hdb
  have hi0 : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
  ihave Hfile : iprop(|={⊤}=> dataBkLeft L' i0 Dl ∗ cl.KBc Dl Dl ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: D) tt V') $$ [Hf HK Hγ Hlive Hr Hc1]
  · iclear Hγ Hc1
    ihave ⟨-, -, HK, -⟩ := dataKB_live (hG := ⟨G, atCtxD L⟩) m cl Dl Dl $$ [Hlive HK]
    · iframe Hlive HK
    ihave Hf := bbolt.fileHoldsMDurS_dur (hG := ⟨G, atCtxD L⟩) i0 Dl $$ Hf
    icases fileHoldsMDurS_crash Q (atCtxD L) (atCtxD L') D tt V' i0 hi0 ⟨J, go!"db", hdb⟩ Dl $$ Hr Hf
      with ⟨Hf, Hr⟩
    imodintro
    iframe Hr HK
    unfold dataBkLeft; ileft; iexact Hf
  imod Hfile with ⟨Hfile, HKc, Hr⟩
  -- (D10) the outcome at the payload's backend
  -- (a closed, settled file: `pend = none`, the crash keeps `d`)
  obtain ⟨d', hdd, hp', hdc⟩ : ∃ d' : DataAbs, d'.db = some Dl ∧ d'.pend = none ∧
      dataAbsCrash d d' :=
    ⟨{ d with pend := none }, hdb0, rfl, .inl rfl⟩
  -- the snapshot directory
  have hlkJ := hlk jd jm J hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  have hjm' : jm ≠ jd := named_ne_root hw hrd h1
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjm').2 (hJm jm h1)) $$ HJs with ⟨Hjm, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨-, -, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  have hDs : ∀ x ∈ i0 :: D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0 :: D, V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    · exact hD jd hrd x h J _ tDJ
  isimp only [DataPh.preMove, Bool.false_eq_true, ↓reduceIte] at Hkept
  ihave Hkept := dataKeptW_of_kept L c V' nec $$ Hkept
  -- (#92 d4 M′ C3) what the take left: a revival kit and the removal facts' weakening (no committed record here)
  imod dataFloor_crashK Q L L' (i0 :: D) tt V' c cl g x noRec $$ Hsi Hr Hix with ⟨Hr, Hix, Hfl⟩
  icases Hfl with (⟨%ko, Hkit, HW⟩ | ⟨%x0', %j', %Js', %Dj', %n', -, Hrc, -⟩)
  rotate_left
  · unfold noRec; iexfalso; iexact Hrc
  imod dataSnap_crash Q L L' (i0 :: D) tt V' c cl g J ko nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hkit HW with ⟨%D4, Hkeep', Hr⟩
  -- the new generation's name `db`
  imod dataDbNameFresh L' V' hV2 J i0 hdb hfs $$ HdbN with Hdn'
  imodintro
  iexists d', true, D4 ++ [i0]
  isplitr; · ipureintro; exact .inl hdc
  isplitl []; · iempintro
  isplitl [Hsp' Hdn' Hcall Hfile Hkeep']
  · unfold dataIdle dataIdleBorn
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iexists jd, J, i0, Dl
    isplitr; · ipureintro; exact ⟨hrd, hdd⟩
    iframe Hsp' Hdn' Hcall Hfile Hkeep'
  isplitl [Hborn HKc Hix]
  · iapply dataCarry_born L L' c cl hdd hlvl x (fun D h => by rw [hdd] at h; cases h; exact hx1)
    iframe Hborn HKc Hix
  isplitr
  · unfold dataSnapIdleTie; iright; ileft; ipureintro; rfl
  simp only [List.append_assoc, List.singleton_append]; iexact Hr


/-- (liveinst T1, D-T1.2, D-T1.4′) `live j false`: the rename's pair promise over `db` and the live take's committed
record (`dataFloorLR`'s `dataRenRec`, `dataRen_pairCrash`) keeps or loses the rename whole. Lost: `db` the old file,
read through the old open's commit invariant (`dataBk_crash`, as `run true`'s), the image's file back at `<j>.snap.db`
and revived, the live take's removal fact the revived index (`dataRmW_live`). Kept: `db` the image's settled file, the
new payload read with `dataKB_live m`, the floor raised to `j` and the removal counter to `j + 1`. -/
theorem dataBody_crash_live_ren (j : w64) (m : DataO) : dataBodyCrashAt (GF := GF) (G := G) (.live j false m) := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hsd hfit hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  simp only [dataBodyAt, dataUnbornIn, dataUnbornOut, dataCarryAt]
  iintro Hr #Hcr #Hsi' Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb -
  icases Hb with ⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %no, %htie, Hborn, Hix, Hsp, Hdn, Hbk, Hγ,
    Hlive, Hfs, HKm, -, Hlm, Hsnaps⟩
  obtain ⟨hdn, hds, hrd, hx1, -, -, hlvl, -, hlvs⟩ := htie
  icases dataH_sh (hG := ⟨G, atCtxD L⟩) c cl g $$ HH with #Hsi
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hwk
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd J := .step jm _ J tDm h2
  -- the name `db`: the old file or the new
  iunfold dataLiveNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataRenName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc, %h0, %cd, %hh0, #Hnc0⟩
  obtain ⟨hh, hcd, hwd⟩ := hh0
  subst hh
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D tt V' c.R J go!"db" (DFrac.own (1 : Qp).half) (h0.log xr er cd)
    (durOldNew i0 is) ⊤ (by simp) $$ Hsi Hr Hn Hnc with ⟨-, Hr, Hn⟩
  -- the live take's committed record and the name `db`, one region: kept or lost whole
  ihave Hfile : iprop(|={⊤}=> ∃ (i' : Ino) (D' : backend.Data) (d' : DataAbs) (x' : Nat)
      (ko : Option (w64 × backend.Data)),
      ⌜V'.now.entry J go!"db" = some (.file i') ∧ dataAbsCrashP (.live j false m) d d' ∧ d'.pend = none ∧
        d'.db = some D' ∧ x' ≤ cl.idx D' ∧ dbLive D'⌝ ∗
      dataBkLeft L' i' D' ∗ cl.KBc D' D' ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i' :: D) tt V' ∗
      dataFloorA (GF := GF) c x' ∗
      snapCrash.reviveG (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) V'
        (dataImgG c cl g) ko ∗ dataRmW L c g ko) $$ [Hix Hn Hr Hbk Hγ Hlive Hfs HKm Hlm Hc1]
  · iunfold dataFloorLR at Hix
    icases Hix with ⟨Hx, %n, %x0, %Js, Hrm, %hn, Hlv, Hreg, Hrec⟩
    obtain ⟨hn1, hxx0, hx0j⟩ := hn
    ihave #Hlbn := monoNatLbOwn_get c.γrm 1 n $$ Hrm
    imod dataRen_pairCrash Q L L' D tt V' c cl g j is i0 Ds xr er j Js J h0 cd hcd hwd $$ Hsi Hr Hrec Hn Hnc0
      with ⟨Hr, %hjr, %hpair, ⟨%hs, Hp, Hns⟩, #Himg⟩
    obtain ⟨-, hjD⟩ := hjr
    rcases hpair with ⟨hsrc, hdb⟩ | ⟨-, hdb⟩
    · -- lost: `db` the old file, read through the old open's commit invariant; the image's file back, revived
      have hi : i0 ∉ D := fun hm => hD jd hrd i0 hm J _ tDJ hdb
      imod dataBk_crash Q L L' D tt V' c cl g no i0 J x Dl hQ nec hdb hi $$ Hc1 Hcr HH Hbk Hγ Hlive Hr
        with ⟨%D', %hD', Hf, HK, Hr⟩
      ihave Hfs := bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L⟩) $$ Hfs
      imodintro
      iexists i0, D', { d with db := some D', pend := none }, x, some (j, Ds)
      isplitr
      · ipureintro
        exact ⟨hdb, .inr ⟨rfl, rfl⟩, rfl, rfl, hD'.1, hD'.2 hlvl⟩
      isplitl [Hf]; · unfold dataBkLeft; iright; iexact Hf
      isplitl [HK]; · iexact HK
      isplitl [Hr]; · iexact Hr
      isplitl [Hx Hrm]
      · unfold dataFloorA; iframe Hx; iexists n; iframe Hrm; ipureintro; exact hn1
      isplitl [Hp Hns Hfs]
      · unfold snapCrash.reviveG
        iexists Js, DFrac.discard, hs, is
        iframe Hp Hns Hfs Himg
        ipureintro; exact hsrc
      iapply dataRmW_live L c g x0 n j Ds (some (j, Ds)) $$ Hlv Hreg Hlbn
      ileft; ipureintro; simp [snapCrash.kidx]
    · -- kept: `db` the image's file, the new payload; the floor raised to `j`, the removal counter to `j + 1`
      have hi : is ∉ D := fun hm => hD jd hrd is hm J _ tDJ hdb
      icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') D tt V' is hi ⟨J, go!"db", hdb⟩ Ds $$ Hr Hfs
        with ⟨Hf', Hr⟩
      ihave ⟨-, -, HK, -⟩ := dataKB_live (hG := ⟨G, atCtxD L⟩) m cl Ds Ds $$ [Hlm HKm]
      · iframe Hlm HKm
      imod mono_nat_own_update (γ := c.γix) (uint.nat j) (by omega) $$ Hx with ⟨Hx, -⟩
      imod mono_nat_own_update (γ := c.γrm) (uint.nat j + 1) (by omega) $$ Hrm with ⟨Hrm, #Hlbj⟩
      imodintro
      iexists is, Ds, { d with db := some Ds, pend := none }, uint.nat j, none
      isplitr
      · ipureintro
        exact ⟨hdb, .inl (.inr ⟨Ds, hds, rfl⟩), rfl, rfl, hjD, hlvs⟩
      isplitl [Hf']
      · unfold dataBkLeft; ileft; iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L'⟩) $$ Hf'
      isplitl [HK]; · iexact HK
      isplitl [Hr]; · iexact Hr
      isplitl [Hx Hrm]
      · unfold dataFloorA; iframe Hx; iexists uint.nat j + 1; iframe Hrm; ipureintro; omega
      isplitr
      · unfold snapCrash.reviveG; iempintro
      iapply dataRmW_live L c g x0 n j Ds none $$ Hlv Hreg Hlbn
      iright; iexact Hlbj
  imod Hfile with ⟨%i0', %D', %d', %x', %ko, %hfo, Hfile, HKc, Hr, Hix, Hkit, HW⟩
  obtain ⟨hdb, hc, hp', hdd, hxD, hlD⟩ := hfo
  -- the snapshot directory
  have hlkJ := hlk jd jm J hrd h1 h2
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J', %hJ', Hio, HJn⟩)
  · iexfalso; ipureintro; exact hno J hlkJ
  rw [hlkJ] at hJ'
  simp only [Option.some.injEq, Node.dir.injEq] at hJ'
  subst hJ'
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  have hjm' : jm ≠ jd := named_ne_root hw hrd h1
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne hjm').2 (hJm jm h1)) $$ HJs with ⟨Hjm, -⟩
  imod dataSnapOpen L' c V' hV2 jd jm J hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hio HJn
    with ⟨-, -, #Hsp', #Hspm, Hraw, Hslots, HdbN, Hcall⟩
  have hDs : ∀ x ∈ i0' :: D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
    · exact hD jd hrd x h J _ tDJ
  have hDt : ∀ x ∈ i0' :: D, V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact file_ne_of_ne hw hdb (.inr (by decide))
    · exact hD jd hrd x h J _ tDJ
  isimp only [DataPh.preMove, Bool.false_eq_true, ↓reduceIte] at Hkept
  ihave Hkept := dataKeptW_of_kept L c V' nec $$ Hkept
  imod dataSnap_crash Q L L' (i0' :: D) tt V' c cl g J ko nec hV2 hlkJ hDs hDt
    $$ Hc2 Hc3 Hcr Hkept HH Hsnaps Hraw Hslots Hr Hkit HW with ⟨%D4, Hkeep', Hr⟩
  -- the new generation's name `db`
  imod dataDbNameFresh L' V' hV2 J i0' hdb hfs $$ HdbN with Hdn'
  imodintro
  iexists d', true, D4 ++ [i0']
  isplitr; · ipureintro; exact hc
  isplitl []; · iempintro
  isplitl [Hsp' Hdn' Hcall Hfile Hkeep']
  · unfold dataIdle dataIdleBorn
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iexists jd, J, i0', D'
    isplitr; · ipureintro; exact ⟨hrd, hdd⟩
    iframe Hsp' Hdn' Hcall Hfile Hkeep'
  isplitl [Hborn HKc Hix]
  · iapply dataCarry_born L L' c cl hdd hlD x' (fun D0 h0 => by rw [hdd] at h0; cases h0; exact hxD)
    iframe Hborn HKc Hix
  isplitr
  · unfold dataSnapIdleTie; iright; ileft; ipureintro; rfl
  simp only [List.append_assoc, List.singleton_append]; iexact Hr

/-- (liveinst T1, D-T1.2) **The crash law at a live install**, by `dur`. -/
theorem dataBody_crash_live (j : w64) (dur : Bool) (m : DataO) :
    dataBodyCrashAt (GF := GF) (G := G) (.live j dur m) := by
  cases dur
  · exact dataBody_crash_live_ren j m
  · exact dataBody_crash_live_dur j m

/-- **The body's crash law** (`dataStore_crash`'s core, private), by sub-state. -/
theorem dataBody_crash (ph : DataPh) : dataBodyCrashAt (GF := GF) (G := G) ph := by
  cases ph with
  | first => exact dataBody_crash_first
  | opened => exact dataBody_crash_opened
  | moved => exact dataBody_crash_moved
  | run o => exact dataBody_crash_run o
  | ropen γo n => exact dataBody_crash_ropen γo n
  | ren j => exact dataBody_crash_ren j
  | live j dur m => exact dataBody_crash_live j dur m

/-! ### A crash that leaves a pending birth born (D1b, `dataBirthCrash`) -/

/-- **A settled whole claim makes one step of a durable spine**: the claim's name `c` split off, its fraction
discarded, its crash promise at the committed bound `0` (every crash leaves a settled claim's names as they are). -/
theorem osSpineDur_settled_cons (L' : GooseLocalGS GF) (R : Roots) (j J : Ino) (c : GoString) (cs : List GoString)
    (J' : Ino) (h : NamesH) (hset : namesSettled j h) (hc : h.cur !! c = some (.dir J)) (E : CoPset)
    (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := atCtxD L') R -∗ osCommitLb (L := atCtxD L') 0 -∗
      osNames (L := atCtxD L') j (.except []) (DFrac.own 1) h -∗
      osSpineDur (hG := ⟨G, atCtxD L'⟩) J cs J' ={E}=∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) j (c :: cs) J' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  iintro #Hsh #Hlb Hn Hs
  have hb : (NameSet.except ([] : List GoString)).inter [c] = .only [c] := by simp [NameSet.inter]
  have hsp := osNames_split (L := atCtxD L') R j (.except []) [c] h hE
  rw [hb] at hsp
  imod hsp $$ Hsh Hn with ⟨H1, -⟩
  imod crashK.osNames_persist j (.only [c]) _ _ $$ H1 with #H1
  imodintro
  rw [osSpineDur_cons]
  iexists h.restrict j (.only [c]), J
  iframe H1 Hs
  have hmem : (NameSet.only [c]).Mem c := by simp [NameSet.Mem]
  isplitr
  · ipureintro
    show restrictN (.only [c]) h.cur !! c = some (.dir J)
    rw [restrictN_lookup _ _ _ hmem]; exact hc
  iunfold nameCrash
  iexists 0
  iframe Hlb
  ipureintro
  intro K _
  rw [NamesH.valAfter_restrict h j (.only [c]) K c hmem, hset K c, hc]

/-- (D1b, 2026-12-09) **A crash that leaves a pending birth born, on the data side** (`dataBirthCrash.law` of
I_comp_crash): the WAL's first `Save` written (`phaseOk (.pending md) b`: the backend's stage `D` not empty, `NewServer`'s
committed buckets) and kept by the crash, the data component's fresh outcome (`dataIdle … false`, `dataCarry … false`)
with the member's lifecycle half `b`; the fresh idle's raw directory, with its files and the snapshot map's authority
(D6, d26b 2026-12-11; until then `snapDirRawNA`, the authority `dataUnbornOut`'s, joined by `snapDirRaw_joinNA`), is the
born idle's, its removal facts weakened from `False`. The two halves agree
and make the birth (`dataBorn`); the carry's stage keeps the
phase (`freshTie_crashK`), so the outcome's `db` is `some D` with `D ≠ ∅`, which refutes every arm of the fresh rows
without a `db` file and gives the payload (`dataKBLeft`); the settled whole claims give the durable spine and the name
`db` (the durable spine from the fresh idle's kept arm, reshape 2026-12-09; until then `osSpineDur_settled_cons`), the file the settled `dataBkLeft`. Nothing else is taken. -/
theorem dataBirthCrash (L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d' : DataAbs) (md : WalMeta)
    (b : DbFresh) (hk : phaseOk cl.C (.pending md) b) (hfs : ∃ cx, theFs GF = some cx) (E : CoPset)
    (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := atCtxD L') c.R -∗ dataIdle L' c cl false d' -∗ dataCarry L' c cl false d' -∗
      dataFresh (hG := ⟨G, atCtxD L'⟩) c.γf (1 : Qp).half b ={E}=∗
      dataIdle L' c cl true d' ∗ dataCarry L' c cl true d' ∗ dataBorn (hG := ⟨G, atCtxD L'⟩) c.γf := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  iintro #Hsh Hidle Hcar Hfm
  iunfold dataCarry at Hcar
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hcar
  icases Hcar with ⟨⟨⟨%b0, Hf0, %htie⟩, HKL⟩, Hx⟩
  iunfold dataFresh at Hf0 Hfm
  icases dghostVar_agree c.γf _ _ _ _ $$ Hf0 Hfm with %hb
  simp only [Option.some.injEq] at hb
  subst hb
  obtain ⟨b', hft', himp⟩ := htie
  obtain ⟨D, rfl, hDl⟩ := himp _ hk (.inl (fun h => by cases h))
  have hD : D ≠ ∅ := dbLive_ne hDl
  obtain ⟨-, hout, -, -⟩ := hft'
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hp, Hidle⟩
  have hdb : d'.db = some D := by
    rcases hout with h | h
    · exact h
    · rw [hp] at h; cases h
  -- the birth
  imod dghostVar_update_halves (none : Option DbFresh) c.γf _ _ $$ Hf0 Hfm with ⟨H1, -⟩
  imod dghostVar_persist $$ H1 with #Hborn
  -- the payload
  iunfold dataKBLeft at HKL
  icases HKL with (⟨%hz, -⟩ | ⟨%D2, %hD2, HK⟩)
  · iexfalso; ipureintro; rw [hdb] at hz; exact hD hz
  rw [hdb] at hD2
  cases hD2
  -- the rows
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hidle
  iunfold dataIdleFresh at Hidle
  icases Hidle with ⟨%jd, %h, %blank, %hjd, -, -, Hm⟩
  icases Hm with (⟨-, %hm0, -⟩ | ⟨%jm, %hm, %hjm, Hmi⟩)
  · iexfalso; ipureintro; have h0 := hm0.2.2; rw [hdb] at h0; exact hD h0
  iunfold dataMemberIdle at Hmi
  icases Hmi with ⟨-, -, Hs1⟩
  icases Hs1 with (⟨-, -, %hs0, -⟩ | ⟨%js, %hs, %hjs, -, Hs2, -, Hcall, Hjs, Hsdb, Hkeep⟩)
  · iexfalso; ipureintro; have h0 := hs0.2.2; rw [hdb] at h0; exact hD h0
  iunfold dataSnapDbIdle at Hsdb
  icases Hsdb with (%hn | ⟨%i, %hi, Hf⟩)
  · iexfalso; ipureintro; have h0 := hn.2; rw [hdb] at h0; exact hD h0
  ihave Hbk : iprop(dataBkLeft L' i D) $$ [Hf]
  · isimp only [hdb, Option.getD_some] at Hf
    icases Hf with (⟨%h0, -⟩ | Hf)
    · iexfalso; ipureintro; exact hD h0
    iunfold dataDbLeftAt at Hf
    iunfold dataBkLeft
    icases Hf with (⟨Hc, -⟩ | ⟨-, Hs'⟩)
    · iright; unfold bbolt.fileHoldsMDurCI; ileft; iexact Hc
    · ileft; iexact Hs'
  imod osCommitLb_zero (L := atCtxD L') with #Hlb
  -- (D6) the raw directory, its removal facts weakened from `False`
  ihave Hkeep := snapCrash.snapDirRaw_mono (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd
    cl.imgC cl.imgC (fun _ => iprop(False)) (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)) $$ [] [] Hkeep
  · iintro !> %i %D0 H; iexact H
  · iintro !> %i H; iexfalso; iexact H
  imodintro
  isplitl [Hs2 Hcall Hjs Hbk Hkeep]
  · iunfold dataIdle
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact hp
    iunfold dataIdleBorn
    iexists jd, js, i, D
    isplitr; · ipureintro; exact ⟨hjd.1, hdb⟩
    iframe Hs2 Hcall Hbk Hkeep
    iunfold dataDbNameW
    isplitr; · ipureintro; exact hfs
    iexists hs
    isplitr; · ipureintro; exact hi
    iframe Hjs
    iunfold nameCrash
    iexists 0
    iframe Hlb
    ipureintro
    intro K _
    unfold durNamed
    rw [hjs.2 K go!"db"]; exact hi
  isplitl [HK Hx]
  · iunfold dataCarry
    simp only [↓reduceIte]
    isplitl [HK]
    · isplitr; · iunfold dataBorn; iexact Hborn
      iexists D
      iframe HK
      ipureintro; exact ⟨hdb, hDl⟩
    icases Hx with ⟨%x, Hx, %hxf⟩
    iexists x; iframe Hx; ipureintro; exact ⟨hxf.1, hxf.2.1, fun h => by cases h⟩
  iunfold dataBorn; iexact Hborn

end crash

end Robust
end EtcdGrove
end Perennial
