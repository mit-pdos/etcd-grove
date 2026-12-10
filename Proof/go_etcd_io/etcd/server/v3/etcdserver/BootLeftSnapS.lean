/- Lean-first (no Rocq counterpart).

**`bootLeft.snapS.law` proved** (#85 route A, bdG, 2026-12-10): `bootstrapSnapshot(cfg)` (`bootstrap.go:214-257`) on
the data directory with its member directory (`bootLeft.sFsn`, `BootLeftStates.lean`), from `bootstrapSnapshot.spec`'s
`.lent` mode, the program's file-extension instances the WAL area's (`bootFs.fsCtx.law`, `bootFs.theFs_area`). Go at
the etcd fork pin: `TouchDirAll(cfg.SnapDir())` makes `member/snap` or probes the existing one (a leftover `.touch`
truncated and removed), the three `RemoveMatchFile`s remove nothing, `snap.New` returns the snapshotter.

* `member/snap` absent (`sn = none`): the member directory lends the call its own claim on `snap`
  (`osNamesLendMk_own`), as `bootstrapSnapshot.spec_fresh` (`BootSnapFresh.lean`); the new directory's claim carved:
  `db`'s claim apart (`bootLeft.dbSideF`, naming nothing), every index's name free in every crash (`carveFree`, from
  the spec's C1 (a) commit bound), the rest `snap.snapDirOwn`'s.
* `member/snap` found (`sn = some (js, hs)`, `snapLeft`): the lender's state on `snap` says it names `js`, so the
  `mkdir` step is never lent (`bootLeft.lendFound`), and the lender's state on `js` carries `snapLeft`'s crash facts
  (`bootLeft.snapP`: no directory, no name over 255 bytes outside the snapshot names but `.touch`, every index's name
  free), which a probe's steps keep (`touchOk` writes only `.touch`: `bootLeft.snapP_touchOk`). The claim after the call
  carved as above, `db` keeping its leftover (`dbLeft`), the index names by `bootLeft.carveFreeV` (free in every crash,
  whatever the commit bound).

Defs tier (a lemma over a spec).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftStates
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-! ### Pure facts -/

section pure
variable [GooseExts]

/-- A restriction's current entry at one of its names is the claim's. -/
theorem bootLeft.restrictCur {h : Fs.NamesH} {j : Fs.Ino} {M : Fs.NameSet} {b : GoString} (hb : M.Mem b) :
    (h.restrict j M).cur !! b = h.cur !! b := by
  show Fs.restrictN _ h.cur !! b = _
  rw [Fs.restrictN_lookup _ _ _ hb]

/-- **The crash facts of a found snapshot directory's claim** (`snapLeft`'s, but at `.touch`): no name outside the
snapshot names but `.touch` is a directory or longer than 255 bytes in any crash state, and every index's name is
free in every crash state. -/
def bootLeft.snapP (js : Fs.Ino) (hs : Fs.NamesH) : Prop :=
  (∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      b ≠ go!".touch" → hs.valAfter js K b ≠ some (.dir J')) ∧
    (∀ (b : GoString) (K : Nat → Prop), (Fs.NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
      hs.valAfter js K b ≠ none → b.length ≤ 255) ∧
    (∀ (i : w64) (K : Nat → Prop), hs.valAfter js K (snap.snapDBName i) = none)

/-- `snapLeft`'s pure facts give the crash facts. -/
theorem bootLeft.snapP_of_left {js : Fs.Ino} {hs : Fs.NamesH}
    (hnd : ∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J'))
    (hlen : ∀ (b : GoString) (K : Nat → Prop), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ none → b.length ≤ 255)
    (hidx : ∀ (i : w64) (K : Nat → Prop), hs.valAfter js K (snap.snapDBName i) = none) :
    bootLeft.snapP js hs :=
  ⟨fun b K J' hb _ => hnd b K J' hb, fun b K hb _ => hlen b K hb, hidx⟩

end pure

/-! ### The lender of a found snapshot directory, and the carve of its index names -/

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **A probe's step keeps every name but `.touch` as a crash finds it.** -/
theorem bootLeft.touchOk_valAfter {J : Fs.Ino} {h h' : Fs.NamesH} (hok : touchOk J h h') {b : GoString}
    (hb : b ≠ go!".touch") (K : Nat → Prop) : h'.valAfter J K b = h.valAfter J K b := by
  classical
  rcases hok with rfl | ⟨x, e, c, rfl, -, -, hw, -, -⟩
  · rfl
  unfold Fs.NamesH.valAfter Fs.NamesH.log
  simp only
  rw [List.filter_append]
  have hnil : [(x, e, c)].filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes J b)) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    have : ¬ (K x ∧ e.op.Writes J b) := fun h => hb (hw b h.2)
    simp [this]
  rw [hnil, List.append_nil]

/-- A probe's step keeps the crash facts. -/
theorem bootLeft.snapP_touchOk {J : Fs.Ino} {h h' : Fs.NamesH} (hok : touchOk J h h') (hP : bootLeft.snapP J h) :
    bootLeft.snapP J h' := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨fun b K J' hb ht => ?_, fun b K hb ht => ?_, fun i K => ?_⟩
  · rw [bootLeft.touchOk_valAfter hok ht]; exact h1 b K J' hb ht
  · rw [bootLeft.touchOk_valAfter hok ht]; exact h2 b K hb ht
  · rw [bootLeft.touchOk_valAfter hok (bootSnap.touch_not_snapName _
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, bootSnap.mem_allW64 i, rfl⟩)))]
    exact h3 i K

/-- **The member directory's claim on `snap` lent, `snap` naming the found directory `js`**: the lender's state on
`snap` is the other half with `snap` naming `js`, so the `mkdir` step (lent only where `snap` names nothing) is never
lent; its state on a directory is the other half of its claim with the crash facts (`bootLeft.snapP`), which a probe's
steps keep. -/
theorem bootLeft.lendFound (jm js : Fs.Ino) :
    ⊢ osNamesLendMk (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half go!"snap"
        (fun h' => iprop(Fs.osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h' ∗
          ⌜h'.cur !! go!"snap" = some (.dir js)⌝))
        (fun J hJ => iprop(Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ ⌜bootLeft.snapP J hJ⌝)) := by
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hn ⟨-, %hs⟩
    rw [hn] at hs
    cases hs
  · iintro !> %J
    unfold osNamesLend
    iintro !> %A %h %β %β' %hn %hsplit ⟨H, %hP⟩
    iapply (osAUnc_of _ _ _ True Fs.osAuMask (fun _ o => by
      iintro Hb
      icases (hsplit o) $$ Hb with ⟨%hok, Hn, Hr⟩
      isplitl [Hn]
      · isplitl [Hn]
        · iexact Hn
        · ipureintro; exact bootLeft.snapP_touchOk hok hP
      · iexact Hr)) $$ %trivial H

open Fs in
/-- **The free names `l` of a directory's claim, one claim each, free in every crash** (`bootSnap.carveFree`'s twin,
for a claim whose names `l` name nothing now and in every crash state, whatever entries it keeps: a found snapshot
directory's index names), the rest of the claim with every other name as a crash finds it. -/
theorem bootLeft.carveFreeV (R : Roots) (d : GoString) (j : Ino) (E : CoPset) (hE : ↑osShN ⊆ E) (n : Nat) :
    ∀ (l X : List GoString) (q qc : Qp) (h : NamesH), l.Nodup → (∀ b ∈ l, b ∉ X) →
    (∀ b ∈ l, NameOk b ∧ PathFits (child d b)) → (∀ b ∈ l, h.cur !! b = none) →
    (∀ b ∈ l, ∀ K : Nat → Prop, h.valAfter j K b = none) →
    ⊢ osInv (GF := GF) -∗ osSharedInv R -∗ osCommitLb n -∗ osPathS R d (DFrac.own q) j -∗
      osCallPerm (callKey R d) qc -∗ osNames j (.except X) (DFrac.own 1) h ={E}=∗
      ([∗list] b ∈ l, backend.fileFreeDurF (child d b)) ∗
      ∃ (q' qc' : Qp) (h' : NamesH), osPathS R d (DFrac.own q') j ∗ osCallPerm (callKey R d) qc' ∗
        osNames j (.except (X ++ l)) (DFrac.own 1) h' ∗
        ⌜∀ b, (NameSet.except (X ++ l)).Mem b → ∀ K : Nat → Prop, h'.valAfter j K b = h.valAfter j K b⌝
  | [], X, q, qc, h, _, _, _, _, _ => by
    iintro #Hinv #Hsh #Hlb Hp Hc Hn
    imodintro
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iexists q, qc, h
    rw [List.append_nil]
    iframe Hp Hc Hn
    ipureintro; exact fun _ _ _ => rfl
  | b :: l, X, q, qc, h, hl, hX, hok, hcur, hv => by
    iintro #Hinv #Hsh #Hlb Hp Hc Hn
    have hbX : b ∉ X := hX b (List.mem_cons_self ..)
    imod osNames_split R j (.except X) [b] h hE $$ Hsh Hn with ⟨Hb, Hr⟩
    have hb : (NameSet.except X).inter [b] = .only [b] := by
      simp only [NameSet.inter, List.filter_cons, List.filter_nil]
      simp [hbX]
    have hd : (NameSet.except X).diff [b] = .except (X ++ [b]) := rfl
    rw [hb, hd]
    rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
    icases (osPathS_frac R d q.half q.half j).1 $$ Hp with ⟨Hp1, Hp2⟩
    icases (osCallPerm_split (callKey R d) qc.half qc.half).1 $$ Hc with ⟨Hc1, Hc2⟩
    have hl' := List.nodup_cons.1 hl
    have hmem : ∀ c ∈ l, (NameSet.except (X ++ [b])).Mem c := fun c hc hm => by
      rcases List.mem_append.1 hm with h' | h'
      · exact hX c (List.mem_cons_of_mem _ hc) h'
      · rw [List.mem_singleton] at h'; subst h'; exact hl'.1 hc
    imod bootLeft.carveFreeV R d j E hE n l (X ++ [b]) q.half qc.half (h.restrict j (.except (X ++ [b]))) hl'.2
      hmem
      (fun c hc => hok c (List.mem_cons_of_mem _ hc))
      (fun c hc => by rw [bootLeft.restrictCur (hmem c hc)]; exact hcur c (List.mem_cons_of_mem _ hc))
      (fun c hc K => by
        rw [NamesH.valAfter_restrict _ _ _ _ _ (hmem c hc)]; exact hv c (List.mem_cons_of_mem _ hc) K)
      $$ Hinv Hsh Hlb Hp2 Hc2 Hr with ⟨Hl, %q'', %qc'', %h'', Hp'', Hc'', Hn'', %he''⟩
    imodintro
    rw [show X ++ b :: l = X ++ [b] ++ l by simp]
    isplitl [Hl Hp1 Hc1 Hb]
    rotate_left
    · iexists q'', qc'', h''
      iframe Hp'' Hc'' Hn''
      ipureintro
      intro c hc K
      rw [he'' c hc K]
      apply NamesH.valAfter_restrict
      intro hm
      exact hc (List.mem_append_left _ hm)
    iapply BigSepL.bigSepL_cons.2
    iframe Hl
    unfold backend.fileFreeDurF backend.nameCrash
    iexists R, d, b, DFrac.own q.half, j, qc.half, h.restrict j (.only [b])
    iframe Hinv Hsh Hp1 Hc1 Hb
    isplitr
    · ipureintro
      exact ⟨rfl, (hok b (List.mem_cons_self ..)).1,
        by rw [bootLeft.restrictCur (by simp [NameSet.Mem])]; exact hcur b (List.mem_cons_self ..),
        (hok b (List.mem_cons_self ..)).2⟩
    iexists n
    iframe Hlb
    ipureintro
    intro K _
    show (h.restrict j (.only [b])).valAfter j K b = none
    rw [NamesH.valAfter_restrict _ _ _ _ _ (by simp [NameSet.Mem])]
    exact hv b (List.mem_cons_self ..) K

end lend

/-! ### After the call: the snapshot directory's claim carved -/

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt]

/-- A snapshot directory's claim whose names are `.touch` (naming nothing) and `db`, `db` taken apart, names nothing. -/
theorem bootLeft.restDb_none {hJ : Fs.NamesH} {J : Fs.Ino} (hJt : hJ.cur !! go!".touch" = none)
    (hJo : ∀ b, (hJ.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) (b : GoString) :
    (hJ.restrict J (.except [go!"db"])).cur !! b = none := by
  by_cases hb : b = go!"db"
  · subst hb
    exact Fs.restrictN_lookup_not _ _ _ (by simp [Fs.NameSet.Mem])
  rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem, hb])]
  cases hc : hJ.cur !! b with
  | none => rfl
  | some v =>
    have hm := hJo b (by rw [hc]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with hm | hm
    · rw [hm, hJt] at hc; cases hc
    · exact absurd hm hb

/-- **The snapshot directory after `bootstrapSnapshot`, carved** (both cases of `bootLeft.snapS_law_holds`): from the
member directory's half spine and call permission, half its claim on `snap` (naming `J`), the whole claim on `J`'s
names (`.touch` naming nothing, at most `db` else, `db` with its leftover) and a commit bound `n`, with either the
spec's C1 (a) bound (a new directory) or the crash facts (a found one): every index's name free in every crash
(`snapFreeAll`), the program's right to the directory (`snap.snapDirOwn`) and `db`'s claim (`bootLeft.dbSideF`). -/
theorem bootLeft.snapTail (ne : backend.FsNoErrAll) (hfs : backend.theFs GF = some ⟨S, ok, has, ne⟩)
    (R : Fs.Roots) (dd : GoString) (jm J : Fs.Ino) (hm' hJ : Fs.NamesH) (n : Nat) (blank : Bool)
    (hd : Fs.DirFits dd) (hclm : cleanAbsPath (path.joinModel [dd, go!"member"]))
    (hJ1 : hm'.cur !! go!"snap" = some (.dir J)) (hJt : hJ.cur !! go!".touch" = none)
    (hJo : ∀ b, (hJ.cur !! b).isSome → b ∈ [go!".touch", go!"db"])
    (hcr : (∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n) ∨ bootLeft.snapP J hJ) :
    ⊢ Fs.osInv (GF := GF) -∗ Fs.osSharedInv R -∗ Fs.osCommitLb n -∗
      Fs.osPathS R (path.joinModel [dd, go!"member"]) (DFrac.own (1 : Qp).half) jm -∗
      Fs.osCallPerm (Fs.callKey R (path.joinModel [dd, go!"member"])) (1 : Qp).half -∗
      Fs.osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) hm' -∗
      Fs.osNames J (.except []) (DFrac.own 1) hJ -∗
      (⌜hJ.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hJ.cur !! go!"db" = some (.file i)⌝ ∗ dbLeft i blank) ={⊤}=∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf dd)) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf dd)) ∗
      bootLeft.dbSideF (config.snapDirOf dd) blank := by
  have hsd := bootSnap.snapDirOf_child hclm
  simp only [snapFreeAll, backend.fileFreeDur, snap.snapDirOwn, snap.snapDirOwnAt, backend.onFs_some hfs]
  iintro #Hinv #Hsh #Hlb HpM HcM Hs HJ Hdb
  icases Fs.osCallPerm_child R _ go!"snap" _ jm (1 : Qp).half $$ HpM HcM with ⟨HpM, Hc⟩
  ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own (1 : Qp).half) jm J hm' bootSnap.nameOk_snap hJ1 $$ HpM Hs
  rw [← hsd]
  have hsP := (Fs.osPathS_frac (GF := GF) R (config.snapDirOf dd) (1 : Qp).half.half (1 : Qp).half.half J).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ HpJ with ⟨HpJ, HpJ2⟩
  have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey R (config.snapDirOf dd)) (1 : Qp).half.half
    (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ Hc with ⟨Hc, Hc2⟩
  imod Fs.osNames_splitAt R J go!"db" hJ CoPset.subseteq_top $$ Hsh HJ with ⟨Hd, Hr⟩
  -- `db`'s claim, with its leftover
  ihave Hdbs : bootLeft.dbSideF (GF := GF) (config.snapDirOf dd) blank $$ [Hd HpJ2 Hc2 Hdb]
  · unfold bootLeft.dbSideF
    iexists R, DFrac.own (1 : Qp).half.half, J, (1 : Qp).half.half, hJ.restrict J (.only [go!"db"])
    iframe Hinv Hsh HpJ2 Hc2 Hd
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]
    iexact Hdb
  iframe Hdbs
  have hl : snap.snapDirNames = go!"db" :: snap.allW64.map snap.snapDBName := rfl
  have hnd := List.nodup_cons.1 (hl ▸ bootSnap.snapNames_nodup)
  have hok : ∀ b ∈ snap.allW64.map snap.snapDBName, NameOk b ∧ Fs.PathFits (Fs.child (config.snapDirOf dd) b) :=
    fun b hb => bootSnap.snapNames_ok hd b (hl ▸ List.mem_cons_of_mem _ hb)
  have hX : ∀ b ∈ snap.allW64.map snap.snapDBName, b ∉ [go!"db"] := fun b hb hm => by
    rw [List.mem_singleton] at hm; subst hm; exact hnd.1 hb
  have hnt : ∀ b ∈ snap.allW64.map snap.snapDBName, b ≠ go!".touch" :=
    fun b hb => bootSnap.touch_not_snapName b (hl ▸ List.mem_cons_of_mem _ hb)
  have hsn : [go!"db"] ++ snap.allW64.map snap.snapDBName = snap.snapDirNames := rfl
  -- the index names carved, the rest's crash facts
  ihave Hcarve : iprop(|={⊤}=> ([∗list] b ∈ snap.allW64.map snap.snapDBName,
        backend.fileFreeDurF (Fs.child (config.snapDirOf dd) b)) ∗
      ∃ (q' qc' : Qp) (h' : Fs.NamesH), Fs.osPathS R (config.snapDirOf dd) (DFrac.own q') J ∗
        Fs.osCallPerm (Fs.callKey R (config.snapDirOf dd)) qc' ∗
        Fs.osNames J (.except snap.snapDirNames) (DFrac.own 1) h' ∗
        ⌜∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
          ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h'.valAfter J K b ≠ some (.dir J')⌝ ∗
        ⌜∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b →
          ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b ≠ none → b.length ≤ 255⌝)
      $$ [HpJ Hc Hr]
  · rcases hcr with hA | hP
    · imod bootSnap.carveFree R (config.snapDirOf dd) J ⊤ CoPset.subseteq_top n (snap.allW64.map snap.snapDBName)
        [go!"db"] (1 : Qp).half.half (1 : Qp).half.half (hJ.restrict J (.except [go!"db"])) hnd.2 hX hok
        (bootLeft.restDb_none hJt hJo)
        (fun xe hxe b hb hw => by
          obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
          rw [← h1]; exact hA xe' hxe' b (hnt b hb) (h2 ▸ hw))
        $$ Hinv Hsh Hlb HpJ Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hc', %he'⟩
      rw [hsn]
      imod Fs.osNames_histCoh R J (.except snap.snapDirNames) (DFrac.own 1) h' CoPset.subseteq_top $$ Hsh Hn'
        with ⟨Hn', %hcoh⟩
      have hv : ∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
          ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b = none := by
        intro b hb ht K hK
        rw [bootSnap.valAfter_committed hcoh hb (fun xe hxe hw => by
          obtain ⟨xe1, hxe1, h1, h2⟩ := he' xe hxe
          obtain ⟨xe2, hxe2, h3, h4, -⟩ := bootSnap.ents_of_restrict hxe1
          rw [← h1, ← h3]; exact hA xe2 hxe2 b ht (h4 ▸ h2 ▸ hw)) K hK]
        exact hc' b
      imodintro
      iframe Hl
      iexists q', qc', h'
      iframe Hp' Hc' Hn'
      ipureintro
      refine ⟨(fun b hb ht K hK J' h => by rw [hv b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
      by_cases ht : b = go!".touch"
      · subst ht; decide
      · exact absurd (hv b hb ht K hK) hne
    · imod bootLeft.carveFreeV R (config.snapDirOf dd) J ⊤ CoPset.subseteq_top n
        (snap.allW64.map snap.snapDBName) [go!"db"] (1 : Qp).half.half (1 : Qp).half.half
        (hJ.restrict J (.except [go!"db"])) hnd.2 hX hok
        (fun b _ => bootLeft.restDb_none hJt hJo b)
        (fun b hb K => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
          rw [Fs.NamesH.valAfter_restrict _ _ (.except [go!"db"]) _ _ (hX _ hb)]
          exact hP.2.2 i K)
        $$ Hinv Hsh Hlb HpJ Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hv'⟩
      rw [hsn] at hv'
      rw [hsn]
      have hv : ∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b → ∀ K : Nat → Prop,
          h'.valAfter J K b = hJ.valAfter J K b := by
        intro b hb K
        rw [hv' b hb K, Fs.NamesH.valAfter_restrict]
        intro hm
        exact hb (hl ▸ List.mem_cons.2 (Or.inl (List.mem_singleton.1 hm)))
      imodintro
      iframe Hl
      iexists q', qc', h'
      iframe Hp' Hc' Hn'
      ipureintro
      refine ⟨(fun b hb ht K _ J' => by rw [hv b hb K]; exact hP.1 b K J' hb ht), fun b hb K _ hne => ?_⟩
      by_cases ht : b = go!".touch"
      · subst ht; decide
      · rw [hv b hb K] at hne; exact hP.2.1 b K hb ht hne
  imod Hcarve with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hnd', %hlen'⟩
  rw [BigSepL.bigSepL_map]
  simp only [bootSnap.snapDBPath_child]
  icases bootSnap.sepL_toMap (fun i => backend.fileFreeDurF (GF := GF) (Fs.child (config.snapDirOf dd) (snap.snapDBName i)))
    snap.allW64 bootSnap.allW64_nodup $$ Hl with ⟨%F, %hF, HF⟩
  imodintro
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    intro i
    exact (hF i).2 (bootSnap.mem_allW64 i)
  iexists J, h', config.snapDirOf dd, R, q', qc', n
  iframe Hinv Hsh Hp' Hc' Hn' Hlb
  ipureintro
  exact ⟨rfl, hnd', hlen'⟩

end tail

/-! ### The law -/

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootLeft.snapS.law`** from `bootstrapSnapshot.spec` (see the file header). -/
theorem bootLeft.snapS_law_holds (hS : bootstrapSnapshot.spec (GF := GF) (hG := hG)) :
    bootLeft.snapS.law (GF := GF) (hG := hG) := by
  intro hC cfg p hlen0 hfits
  obtain ⟨a, c⟩ := p
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  letI := a.ext; letI := a.semOk; letI := a.has
  simp only [bootLeft.sFsn, bootLeft.dataMemA, bootLeft.dataMemF, bootLeft.sFx0, srvRestartDirs,
    bootFs.restartDir, backend.onFs_some hfs]
  iintro %Φ ⟨#Hpkg, #Hzlg, Hd⟩ HΦ
  icases Hd with ⟨%jd, %h, %jm, %hm, %hp, #Hinv, #Hsh, #Hab, Hp, Hperm, Hn, Htl, Hnm, Hsnap⟩
  obtain ⟨hdR, hdr, hcl, hlen, hnames, hjm, hmnames, hmt⟩ := hp
  have hmch := bootSnap.memberDir_child hcl
  have hclm : cleanAbsPath (path.joinModel [cfg.DataDir', go!"member"]) := by
    rw [hmch]; exact bootFs.cleanAbsPath_child hcl bootFs.pathElemOk_member
  have hmlen : (path.joinModel [cfg.DataDir', go!"member"]).length < 2 ^ 60 := by
    rw [hmch]; simp [Fs.child, slashB]; omega
  -- the member directory's spine and call permission, from the data directory's claim on `member`
  imod Fs.osNames_splitAt a.R jd go!"member" h CoPset.subseteq_top $$ Hsh Hn with ⟨Hm, Hrest⟩
  have hjm1 : (h.restrict jd (.only [go!"member"])).cur !! go!"member" = some (.dir jm) := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]; exact hjm
  imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
  icases Fs.osCallPerm_child a.R cfg.DataDir' go!"member" _ jd 1 $$ Hpd Hperm with ⟨Hpd, Hperm⟩
  ihave HpM := Fs.osPathS_child a.R cfg.DataDir' go!"member" (DFrac.own 1) jd jm _ bootFs.nameOk_member hjm1
    $$ Hp Hm
  -- the data directory's probe's claim (its `restartDir`)
  imod Fs.osNames_split a.R jd (.except [go!"member"]) [go!".touch"] _ CoPset.subseteq_top $$ Hsh Hrest
    with ⟨Hdt, -⟩
  have hb1 : (Fs.NameSet.except [go!"member"]).inter [go!".touch"] = .only [go!".touch"] := by decide
  rw [hb1]
  have hdtc : ((h.restrict jd (.except [go!"member"])).restrict jd (.only [go!".touch"])).cur !! go!".touch" =
      h.cur !! go!".touch" := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem]), bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]
  -- the member directory's claims: `snap` (lent to the call) and `.touch` (its `restartDir`)
  imod Fs.osNames_splitAt a.R jm go!"snap" hm CoPset.subseteq_top $$ Hsh Hnm with ⟨Hs, Hmr⟩
  imod Fs.osNames_split a.R jm (.except [go!"snap"]) [go!".touch"] _ CoPset.subseteq_top $$ Hsh Hmr
    with ⟨Hmt, -⟩
  have hb2 : (Fs.NameSet.except [go!"snap"]).inter [go!".touch"] = .only [go!".touch"] := by decide
  rw [hb2]
  have hmtc : ((hm.restrict jm (.except [go!"snap"])).restrict jm (.only [go!".touch"])).cur !! go!".touch" =
      none := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem]), bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]
    exact hmt
  rw [← hmch]
  -- the call, in each case; then the snapshot directory carved (`bootLeft.snapTail`)
  ihave HK : iprop(▷ ∀ ss : Loc, (snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      bootLeft.dbSideF (config.snapDirOf cfg.DataDir') c.isBlank ∗
      Fs.osPathS a.R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own (1 : Qp).half) jm ∗
      Fs.osCallPerm (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"])) (1 : Qp).half) -∗
      Φ #ss) $$ [HΦ Hpd Hdt Htl Hmt]
  · inext
    iintro %ss ⟨#Hss, Hfree, Hown, Hdbs, HpM, HpermM⟩
    have hsK := (Fs.osCallPerm_split (GF := GF) (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"]))
      (1 : Qp).half.half (1 : Qp).half.half).1
    rw [Qp.half_add_half] at hsK
    icases hsK $$ HpermM with ⟨Hck, Hckd⟩
    ihave Hckd : Fs.osCallPerm (Fs.callKey a.R (Fs.child cfg.DataDir' go!"member")) (1 : Qp).half.half $$ [Hckd]
    · iapply Fs.osCallPerm_congr _ (congrArg (Fs.callKey a.R) hmch) $$ Hckd
    icases Fs.osCallPerm_unchild a.R cfg.DataDir' go!"member" _ jd _ $$ Hpd Hckd with ⟨Hpd, Hckd⟩
    iapply HΦ
    simp only [srvRestartDirs, bootFs.restartDir, backend.onFs_some hfs]
    iframe Hss Hfree Hown Hdbs
    isplitl [Hpd Hckd Hdt Htl]
    · iexists a.R, jd, DFrac.own 1, ((h.restrict jd (.except [go!"member"])).restrict jd (.only [go!".touch"])),
        (1 : Qp).half.half
      isplitr
      · ipureintro; omega
      iframe Hinv Hsh Hab Hpd Hckd Hdt
      rw [hdtc]
      iunfold touchLeft at Htl
      iexact Htl
    iexists a.R, jm, DFrac.own (1 : Qp).half,
      ((hm.restrict jm (.except [go!"snap"])).restrict jm (.only [go!".touch"])), (1 : Qp).half.half
    isplitr
    · ipureintro; exact hmlen
    iframe Hinv Hsh Hab HpM Hck Hmt
    ileft; ipureintro; exact hmtc
  icases Hsnap with (⟨%hnone, -⟩ | ⟨%js, %hs, %hsnapJ, HJs, Hsl⟩)
  · -- `member/snap` absent: the member directory lends the call its own claim on `snap`
    have hms0 : (hm.restrict jm (.only [go!"snap"])).cur !! go!"snap" = none := by
      rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]; exact hnone
    imod Fs.osNames_restrictCur a.R jm (.only [go!"snap"]) _ _ CoPset.subseteq_top $$ Hsh Hs with ⟨Hs, %hrc⟩
    icases (Fs.osNames_join jm _ _ _ _ (Qp.half_add_half 1)).2 $$ Hs with ⟨Hsq, Hsr⟩
    ihave #HLm := osNamesLendMk_own (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half go!"snap"
      (by simp [Fs.NameSet.Mem])
    have hS1 := hS cfg (.lent a.R jm 1 (hm.restrict jm (.only [go!"snap"])) none (1 : Qp).half (1 : Qp).half
        (fun h' => iprop(Fs.osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h' ∗
          ⌜Fs.restrictN (.only [go!"snap"]) h'.cur = h'.cur⌝))
        (fun J hJ => Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ)) hlen0 hfits
    simp only [backend.onFs_some hfs] at hS1
    iapply wp_fupd
    wp_apply hS1 $$ [HpM Hperm Hsq Hsr] as %ss ⟨#Hss, %hm', %J, %hJ, %n, %hpost, -, -, -, HpM, Hperm, Hsq,
        ⟨Hsr, -⟩, HJq, HJr, #Hcm⟩
    · iframe HpM Hperm Hsq Hsr; iframe #
      isimp only [bootSnapPre]
      ipureintro
      exact ⟨Qp.half_add_half 1, hrc, hms0⟩
    obtain ⟨hJ1, -, -, -, hJ4, hJt, hJo, hJdb⟩ := hpost
    have hJdb' : hJ.cur !! go!"db" = none := hJdb
    ihave Hsm := (Fs.osNames_join jm _ _ _ hm' (Qp.half_add_half 1)).1 $$ [Hsq Hsr]
    · iframe
    ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
    · iframe
    have hsN := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half hm').1
    rw [Qp.half_add_half] at hsN
    icases hsN $$ Hsm with ⟨Hsm, -⟩
    have hsP := (Fs.osPathS_frac (GF := GF) a.R (path.joinModel [cfg.DataDir', go!"member"])
      (1 : Qp).half (1 : Qp).half jm).1
    rw [Qp.half_add_half] at hsP
    icases hsP $$ HpM with ⟨HpM, HpM2⟩
    have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"]))
      (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half] at hsC
    icases hsC $$ Hperm with ⟨Hperm, Hperm2⟩
    imod bootLeft.snapTail ne hfs a.R cfg.DataDir' jm J hm' hJ n c.isBlank hfits hclm hJ1 hJt hJo
      (.inl (hJ4 trivial)) $$ Hinv Hsh Hcm HpM Hperm Hsm HJ [] with ⟨Hfree, Hown, Hdbs⟩
    · ileft; ipureintro; exact hJdb'
    imodintro
    iapply HK
    iframe Hss Hfree Hown Hdbs HpM2 Hperm2
  · -- `member/snap` found: lent with the found directory's state (`bootLeft.lendFound`)
    iunfold snapLeft at Hsl
    icases Hsl with ⟨%hsn, Hst, Hsdb, %hnd, %hlen', %hidx⟩
    have hP := bootLeft.snapP_of_left hnd hlen' hidx
    ihave Hsdb' : iprop(⌜hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ ∗
        (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeft i c.isBlank)) $$ [Hsdb]
    · icases Hsdb with (%h0 | ⟨%i, %hi, Hdl⟩)
      · isplitr
        · ipureintro; exact .inl h0
        ileft; ipureintro; exact h0
      · isplitr [Hdl]
        · ipureintro; exact .inr ⟨i, hi⟩
        iright; iexists i; iframe Hdl; ipureintro; exact hi
    icases Hsdb' with ⟨%hdbp, Hsdb⟩
    have hms1 : (hm.restrict jm (.only [go!"snap"])).cur !! go!"snap" = some (.dir js) := by
      rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]; exact hsnapJ
    ihave Htmp : WalFs.tmpEnt (GF := GF) (hs.cur !! go!".touch") $$ [Hst]
    · iunfold touchLeft at Hst
      icases Hst with (%hn | ⟨%i, %hi, Hf⟩)
      · rw [hn]; unfold WalFs.tmpEnt; iempintro
      · rw [hi]; unfold WalFs.tmpEnt; iexact Hf
    icases (Fs.osNames_join js (.except []) _ _ hs (Qp.half_add_half 1)).2 $$ HJs with ⟨HJq, HJr⟩
    icases (Fs.osNames_join jm (.only [go!"snap"]) _ _ _ (Qp.half_add_half 1)).2 $$ Hs with ⟨Hsq, Hsr⟩
    ihave #HL := bootLeft.lendFound (GF := GF) jm js
    have hS1 := hS cfg (.lent a.R jm 1 (hm.restrict jm (.only [go!"snap"])) (some (js, hs)) (1 : Qp).half
        (1 : Qp).half
        (fun h' => iprop(Fs.osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h' ∗
          ⌜h'.cur !! go!"snap" = some (.dir js)⌝))
        (fun J hJ => iprop(Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ ⌜bootLeft.snapP J hJ⌝)))
        hlen0 hfits
    simp only [backend.onFs_some hfs] at hS1
    iapply wp_fupd
    wp_apply hS1 $$ [HpM Hperm Hsq Hsr HJq HJr Htmp] as %ss ⟨#Hss, %hm', %J, %hJ, %n, %hpost, -, -, -, HpM,
        Hperm, Hsq, ⟨Hsr, -⟩, HJq, ⟨HJr, %hPJ⟩, #Hcm⟩
    · isimp only [bootSnapPre]
      iframe HpM Hperm Hsq Hsr HJq HJr Htmp; iframe #
      ipureintro
      exact ⟨Qp.half_add_half 1, hms1, ⟨hms1, hsn, hdbp⟩, hP⟩
    obtain ⟨hJ1, hJjs, -, -, -, hJt, hJo, hJdb⟩ := hpost
    have hJdb' : hJ.cur !! go!"db" = hs.cur !! go!"db" := hJdb
    ihave Hsm := (Fs.osNames_join jm _ _ _ hm' (Qp.half_add_half 1)).1 $$ [Hsq Hsr]
    · iframe
    ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
    · iframe
    have hsN := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half hm').1
    rw [Qp.half_add_half] at hsN
    icases hsN $$ Hsm with ⟨Hsm, -⟩
    have hsP := (Fs.osPathS_frac (GF := GF) a.R (path.joinModel [cfg.DataDir', go!"member"])
      (1 : Qp).half (1 : Qp).half jm).1
    rw [Qp.half_add_half] at hsP
    icases hsP $$ HpM with ⟨HpM, HpM2⟩
    have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"]))
      (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half] at hsC
    icases hsC $$ Hperm with ⟨Hperm, Hperm2⟩
    imod bootLeft.snapTail ne hfs a.R cfg.DataDir' jm J hm' hJ n c.isBlank hfits hclm hJ1 hJt hJo
      (.inr hPJ) $$ Hinv Hsh Hcm HpM Hperm Hsm HJ [Hsdb] with ⟨Hfree, Hown, Hdbs⟩
    · rw [hJdb']; iexact Hsdb
    imodintro
    iapply HK
    iframe Hss Hfree Hown Hdbs HpM2 Hperm2
  -- the two directories' restart rows

end law

end EtcdGrove
end Perennial
