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

end pure

/-! ## Route (A)'s claims of a first start -/

/-! ## The pinned handles -/

/-! ## The crash law, by sub-state -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-! ### What the take left, at the crash (#92 d4 M′ C3, ledger "#92 d4 M′ C2/C3", change 5)

The snapshot directory's removal facts (`dataRmG`: the counter past `i`, or the generation's take mark at `i`) weakened
to the counter alone at the crash, from the floor's take state: none made (the floor's half of the take token refutes
every mark), lent (the mark's index revived from the lend record, `ko`), done (the counter past the mark's index), or
committed (`ren j`: the rename kept raises the counter; lost, the source revived). -/

theorem w64_eq_of_nat {i j : w64} (h : uint.nat i = uint.nat j) : i = j := by
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat] at h ⊢
  omega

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

end crash

end Robust
end EtcdGrove
end Perennial
