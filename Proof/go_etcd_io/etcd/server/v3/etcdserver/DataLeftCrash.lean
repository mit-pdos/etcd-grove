/- Lean-first (no Rocq counterpart).

# The data directory at a first start's crash (B4 S22, 2026-12-04)

`notes/etcd-crash-b4.md` (F0, the data half): from the slot's data row (`dataKeepF`: half of each claim on the data
directory's names, in a shape every crash keeping the committed entries leaves as a first start's leftovers,
`dataLeftH`; the `db` row at `e = false`), a crash (`crashRest_region'`: the kept set `K`, each claimed name as right
after its last kept entry) and the new generation's whole claims on the directories given back (`bootRest`), the new
generation's data directory in the settled form `dataLeft0` (`namesOf_nil_settled`): the `.touch` probes' files taken
from the crash rest (`crashRest_take_bare`), `db` from the row (`dbKeepF_crash`). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BootCrashSub
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

/-! ## Pure facts of the crashed tree -/

section pure
variable [GooseExts]

theorem tDesc_trans {m : Tree} {J K K' : Ino} (h1 : WalFs.TDesc m J K) (h2 : WalFs.TDesc m K K') :
    WalFs.TDesc m J K' := by
  induction h2 with
  | refl => exact h1
  | step K0 b K1 _ he ih => exact .step K0 b K1 ih he

/-- Every directory the WAL area's crash boot takes is under the area's root. -/
theorem tDesc_of_taken {m : Tree} {jr t : Ino} (ht : t ∈ WalFs.bootTaken m jr) : WalFs.TDesc m jr t := by
  unfold WalFs.bootTaken at ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact .refl
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨⟨a, J⟩, hJ, e⟩ := List.mem_map.1 h
    simp only at e; subst e
    exact .step jr a J .refl (WalFs.mem_bootWals.1 hJ).2
  · obtain ⟨⟨a, j'⟩, hj', e⟩ := List.mem_map.1 h
    simp only at e; subst e
    obtain ⟨-, J, he, hd, -⟩ := WalFs.mem_bootSubs.1 hj'
    exact tDesc_trans (.step jr a J .refl he) hd

/-- Nothing is under two distinct roots. -/
theorem tDesc_two_roots {R : List (GoString × Ino)} {m : Tree} (hw : TreeWf R m) {r rd : GoString}
    {jr jd j : Ino} (hr : (r, jr) ∈ R) (hrd : (rd, jd) ∈ R) (hne : jd ≠ jr)
    (h1 : WalFs.TDesc m jd j) (h2 : WalFs.TDesc m jr j) : False := by
  rcases WalFs.tDesc_forest (WalFs.uniqNames_of_wf hw) h1 h2 with d | d
  · exact hne (WalFs.tDesc_root hw hr d)
  · exact hne (WalFs.tDesc_root hw hrd d).symm

/-- **A directory under another root is given back** by the WAL area's crash boot. -/
theorem mem_bootRest_desc {R : List (GoString × Ino)} {m : Tree} (hw : TreeWf R m) {r rd : GoString}
    {jr jd j : Ino} (hr : (r, jr) ∈ R) (hrd : (rd, jd) ∈ R) (hne : jd ≠ jr) (hd : WalFs.TDesc m jd j) :
    j ∈ WalFs.bootRest m jr :=
  List.mem_filter.2 ⟨WalFs.mem_dom.2 (WalFs.tDesc_mem hw (hw.1 _ (.root rd jd hrd)) hd),
    decide_eq_true (fun ht => tDesc_two_roots hw hr hrd hne hd (tDesc_of_taken ht))⟩

/-- A file under another root is none the WAL area's crash boot took. -/
theorem not_inAreaDir_desc {R : List (GoString × Ino)} {m : Tree} (hw : TreeWf R m) {r rd : GoString}
    {jr jd j : Ino} (hr : (r, jr) ∈ R) (hrd : (rd, jd) ∈ R) (hne : jd ≠ jr) (hd : WalFs.TDesc m jd j)
    {b : GoString} {i : Ino} (he : m.entry j b = some (.file i)) : ¬ WalFs.InAreaDir m jr i := by
  rintro ⟨J, b', a, h1, h2⟩
  have e := (hw.2.2.2.2 _ _ _ _ _ he h1).1
  subst e
  exact tDesc_two_roots hw hr hrd hne hd (.step jr a j .refl h2)

/-- A directory an entry names is no root. -/
theorem named_ne_root {R : List (GoString × Ino)} {m : Tree} (hw : TreeWf R m) {rd : GoString} {jd j : Ino}
    {b : GoString} {j' : Ino} (hrd : (rd, jd) ∈ R) (he : m.entry j b = some (.dir j')) : j' ≠ jd := by
  rintro rfl; exact hw.2.2.2.1 _ _ _ he rd hrd

/-- Two entries naming one file are one. -/
theorem file_ne_of_ne {R : List (GoString × Ino)} {m : Tree} (hw : TreeWf R m) {j0 j : Ino} {b0 b : GoString}
    {i0 : Ino} (h0 : m.entry j0 b0 = some (.file i0)) (hne : j0 ≠ j ∨ b0 ≠ b) :
    m.entry j b ≠ some (.file i0) := by
  intro h
  have e := hw.2.2.2.2 _ _ _ _ _ h0 h
  rcases hne with hne | hne
  · exact hne e.1
  · exact hne e.2

/-- The new generation's whole claim on a directory's names knows what the tree names. -/
theorem namesOf_except_cur (V : Hist) (j : Ino) (b : GoString) :
    (namesOf V j (.except [])).cur !! b = V.now.entry j b := by
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), entsOf_lookup]

end pure

/-! ## Claims as a list -/

section claims
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- The slot's halves of the data directory's claims, as `crashRest_region'` takes them. -/
def dataCl (jd : Ino) (hd : NamesH) : DataSub → List (Claim × DFrac)
  | none => [((jd, .except [], hd), DFrac.own (1 : Qp).half)]
  | some (jm, hm, none) => [((jd, .except [], hd), DFrac.own (1 : Qp).half),
      ((jm, .except [], hm), DFrac.own (1 : Qp).half)]
  | some (jm, hm, some (js, hs)) => [((jd, .except [], hd), DFrac.own (1 : Qp).half),
      ((jm, .except [], hm), DFrac.own (1 : Qp).half), ((js, .except [], hs), DFrac.own (1 : Qp).half)]

theorem dataCl_hs (jd : Ino) (hd : NamesH) (ms : DataSub) :
    ((dataCl jd hd ms).map (·.1)).map (·.2.2) = dataHs hd ms := by
  rcases ms with _ | ⟨jm, hm, _ | ⟨js, hs⟩⟩ <;> rfl

theorem dataCl_claims (L : GooseLocalGS GF) (jd : Ino) (hd : NamesH) (ms : DataSub) :
    osNames (L := L) jd (.except []) (DFrac.own (1 : Qp).half) hd ∗
      dataSubClaims (hG := ⟨G, L⟩) (1 : Qp).half ms ⊢ osClaims L (dataCl jd hd ms) := by
  rcases ms with _ | ⟨jm, hm, _ | ⟨js, hs⟩⟩
  · iintro ⟨H1, -⟩
    unfold osClaims dataCl
    simp only [BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
    iframe H1
  · iintro ⟨H1, H2⟩
    unfold osClaims dataCl dataSubClaims
    simp only [BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
    iframe H1 H2
  · iintro ⟨H1, H2⟩
    unfold osClaims dataCl dataSubClaims
    simp only [BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
    icases H2 with ⟨H2, H3⟩
    iframe H1 H2 H3

/-- A file of the new generation taken from the crash rest without the old generation's resources: the new
generation's start resources of what the crash kept (named files are kept). -/
theorem crashRest_take_bare (Q : OsState → OsState → Prop) (hL hL' : OsGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (i : Ino) (hi : i ∉ D) :
    crashRest Q hL hL' D tt V' ⊢
      ∃ fo, ⌜Named V'.now i → fo.isSome⌝ ∗ fileStartO hL' i fo ∗ crashRest Q hL hL' (i :: D) tt V' := by
  unfold crashRest
  iintro ⟨%Γb, %Γm, %F, %st, %st', %Γf, %Γt, %hrel, Hab, Ham, Hfs, HAt, Htok, Ht, Hsh⟩
  obtain ⟨hwf, hcoh, hcr, hQ, hF, hroots, hV, hnamed⟩ := hrel
  icases files_take hL' F i $$ Hfs with ⟨Hf, Hfs⟩
  have hFi := hF i hi
  iexists F !! i
  iframe Hf
  isplitr
  · ipureintro; exact fun hn => by rw [hFi]; exact hnamed i hn
  iexists Γb, Γm, GMap.delete i F, st, st', Γf, Γt
  iframe Hab Ham Hfs HAt Htok Ht Hsh
  ipureintro
  exact ⟨hwf, hcoh, hcr, hQ, crashRest_files_delete hF, hroots, hV, hnamed⟩

/-- **A probe name after a crash**: nothing, or a file the tree names, taken whole from the crash rest. -/
theorem touch_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (j : Ino) (h' : NamesH) (hcur : h'.cur !! go!".touch" = V'.now.entry j go!".touch")
    (htp : V'.now.entry j go!".touch" = none ∨ ∃ i, V'.now.entry j go!".touch" = some (.file i))
    (hD : ∀ i ∈ D, V'.now.entry j go!".touch" ≠ some (.file i)) :
    crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ⊢
      ∃ D1 : List Ino, ⌜∀ i ∈ D1, V'.now.entry j go!".touch" = some (.file i)⌝ ∗
        touchLeft (hG := ⟨G, L'⟩) h' ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D1 ++ D) tt V' := by
  rcases htp with hn | ⟨i, hi⟩
  · iintro Hr
    iexists []
    iframe Hr
    isplitr
    · ipureintro; intro i hi; cases hi
    unfold touchLeft; ileft; ipureintro; rw [hcur, hn]
  · have hiD : i ∉ D := fun hm => hD i hm hi
    iintro Hr
    icases crashRest_take_bare Q _ _ D tt V' i hiD $$ Hr with ⟨%fo, %hfo, Hf, Hr⟩
    obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hfo ⟨j, go!".touch", hi⟩)
    iexists [i]
    iframe Hr
    isplitr
    · ipureintro; intro i' hi'; rw [List.mem_singleton.1 hi']; exact hi
    unfold touchLeft; iright; iexists i
    isplitr
    · ipureintro; rw [hcur, hi]
    unfold fileStartO
    iapply WalFs.osFileStart_trFile L' i f
    iexact Hf

end claims

end EtcdGrove
end Perennial

end
