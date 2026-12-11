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
private theorem namesOf_except_cur (V : Hist) (j : Ino) (b : GoString) :
    (namesOf V j (.except [])).cur !! b = V.now.entry j b := by
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), entsOf_lookup]

/-- Two roots of one directory are one (`RootsOk`'s distinct inodes). -/
theorem roots_snd_inj {R : List (GoString × Ino)} (h : (R.map (·.2)).Nodup) {a b : GoString} {j : Ino}
    (ha : (a, j) ∈ R) (hb : (b, j) ∈ R) : a = b := by
  induction R with
  | nil => cases ha
  | cons x R ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    · rw [← e] at e'; cases e'; rfl
    · subst e; exact (h.1 (List.mem_map_of_mem (f := fun x => x.snd) hb')).elim
    · subst e'; exact (h.1 (List.mem_map_of_mem (f := fun x => x.snd) ha')).elim
    · exact ih h.2 ha' hb'

end pure

/-! ## The opened `db` row at a crash (hNS H7, N4 T4 rev. 2) -/

section openCrash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [lctx : GoLocalContext] [go.BasicIntoValInj] [sem : go.Semantics]

/-- (hNS H7, N4 T4 rev. 2, 2026-12-08; etcd-grove-03 #84 7515997593) **The opened `db` row's crash law** (`dbKeepF_crash`'s
sibling, an update needing `crashed`): a crash keeping the claim's entries below the bound, whose tree names `db` the
file `i` (so `i` is the record's inode, by `pendNamed`), leaves `dbLeftK i false`: the record's crash law
(`bkRecTok_crash`) gives bbolt's crash record or the durable file `Close` left, with the payload; the crash
(`backend.dbCrash`, over bbolt's crash premise `hQ`, or `fileHoldsMDurC_crash`) the file at one of the record's data;
the law (O4) with the row's pending `γc` the leftover. -/
theorem dbOpenF_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) [semL : @go.Semantics _ L.goose_go_local_context _]
    [bsemL : @go_etcd_io.etcd.server.v3.storage.backend.Assumptions _ _ L.goose_go_local_context _] (Dx : List Ino) (V' : Hist) (js : Ino) (hs : NamesH) (n : Nat) (γc γo : GName)
    (K : Nat → Prop) (i : Ino) (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hent : V'.now.entry js go!"db" = some (.file i)) (hf : hs.valAfter js K go!"db" = some (.file i))
    (hi : i ∉ Dx) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dx true V' -∗
      dbOpenF (hG := ⟨G, L⟩) js hs n γc γo -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗
      dbLeftK (hG := ⟨G, L'⟩) i false ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: Dx) true V' := by
  iintro Hr Hk #Hcr
  iunfold dbOpenF at Hk
  icases Hk with ⟨%i0, %D, %KB, %hp, Hrec, Hlc1, Hlc2, Hc, Hlaw⟩
  obtain ⟨hfs, hpn⟩ := hp
  iunfold srvOpenLeftLaw at Hlaw
  have hii : i0 = i := by
    rcases hpn K hK with h | h <;> rw [hf] at h
    · cases h
    · cases h; rfl
  subst hii
  imod backend.bkRecTok_crash (hG := ⟨G, L⟩) i0 D KB γo $$ [Hrec Hlc1 Hlc2] with Hb
  · iframe Hrec Hcr Hlc1 Hlc2
  icases Hb with (⟨%γd, %Dl, %Dn, Hrec, HK⟩ | ⟨%Dl, %Dn, Hfd, HK⟩)
  · imod backend.dbCrash Q L L' γd i0 Dl Dn hQ Dx hi V' ⟨js, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iframe Hr
    iapply Hlaw $$ %L' %i0 %Dl %Dn %D' %hD' HK Hc Hf'
  · obtain ⟨⟨Sc, okc, hasc, nec⟩, -⟩ := hfs
    have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
    subst hSc
    have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
    isimp only [backend.dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurC_crash Q L L' Dx true V' i0 hi ⟨js, go!"db", hent⟩ Dn $$ Hr Hfd with ⟨Hf', Hr⟩
    imodintro
    iframe Hr
    iapply Hlaw $$ %L' %i0 %Dl %Dn %Dn %(Or.inr rfl) HK Hc
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf'

end openCrash

/-! ## Claims as a list -/

section claims
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (hNS H7, N2 B2) **A directory's claims at one half**, as `crashRest_region'` takes them. -/
def dirClL (j : Ino) (c : DirCl) : List (Claim × DFrac) :=
  (c.claims j).map (fun p => ((j, p.1, p.2), DFrac.own (1 : Qp).half))

theorem dirClL_hs (j : Ino) (c : DirCl) : ((dirClL j c).map (·.1)).map (·.2.2) = c.hs := by
  cases c <;> rfl

theorem dirClL_claims (L : GooseLocalGS GF) (j : Ino) (c : DirCl) :
    DirCl.own (hG := ⟨G, L⟩) j (1 : Qp).half c ⊢ osClaims L (dirClL j c) := by
  cases c <;> exact .rfl

theorem osClaims_append (L : GooseLocalGS GF) (l1 l2 : List (Claim × DFrac)) :
    osClaims L (l1 ++ l2) ⊣⊢ osClaims L l1 ∗ osClaims L l2 := by
  unfold osClaims; exact BigSepL.bigSepL_append

/-- (hNS H7, N2 B2) **The entries a crash keeps of a directory's claims**: when the crash found every claim of a list
holding `dirClL j c` at its history after the kept set `K` (`RegionCrashed`'s), the directory's names are `c.val`. -/
theorem dirClL_val (ent : Ino → GoString → Option Node) (j : Ino) (c : DirCl) (K : Nat → Prop)
    (cl : List (Claim × DFrac)) (hsub : ∀ x ∈ dirClL j c, x ∈ cl)
    (h3 : ∀ c' ∈ cl.map (·.1), ∀ b, c'.2.1.Mem b → ent c'.1 b = c'.2.2.valAfter c'.1 K b) :
    ∀ b, ent j b = c.val j K b := by
  intro b
  cases c with
  | whole h =>
    exact h3 (j, .except [], h)
      (List.mem_map.2 ⟨_, hsub ((j, .except [], h), DFrac.own (1 : Qp).half) (by simp [dirClL, DirCl.claims]), rfl⟩) b
      (by simp [NameSet.Mem])
  | split x h1 h2 =>
    by_cases hb : b = x
    · subst hb
      simp only [DirCl.val, if_pos rfl]
      exact h3 (j, .only [b], h1)
        (List.mem_map.2 ⟨_, hsub ((j, .only [b], h1), DFrac.own (1 : Qp).half) (by simp [dirClL, DirCl.claims]), rfl⟩) b
        (by simp [NameSet.Mem])
    · simp only [DirCl.val, if_neg hb]
      exact h3 (j, .except [x], h2)
        (List.mem_map.2 ⟨_, hsub ((j, .except [x], h2), DFrac.own (1 : Qp).half) (by simp [dirClL, DirCl.claims]), rfl⟩) b
        (by simp [NameSet.Mem, hb])

/-- The slot's halves of the data directory's claims, as `crashRest_region'` takes them. (hNS H7, N2 B2) The data and
member directories' as `DirCl`s (`dirClL`). -/
def dataCl (jd : Ino) (cd : DirCl) : DataSub → List (Claim × DFrac)
  | none => dirClL jd cd
  | some (jm, cm, none) => dirClL jd cd ++ dirClL jm cm
  | some (jm, cm, some (js, hs)) => dirClL jd cd ++ dirClL jm cm ++ [((js, .except [], hs), DFrac.own (1 : Qp).half)]

theorem dataCl_hs (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ((dataCl jd cd ms).map (·.1)).map (·.2.2) = dataHs cd ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;>
    simp only [dataCl, dataHs, List.map_append, dirClL_hs] <;> rfl

theorem dataCl_claims (L : GooseLocalGS GF) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half cd ∗
      dataSubClaims (hG := ⟨G, L⟩) (1 : Qp).half ms ⊢ osClaims L (dataCl jd cd ms) := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · iintro ⟨H1, -⟩
    unfold dataCl
    iapply dirClL_claims; iexact H1
  · iintro ⟨H1, H2⟩
    unfold dataCl dataSubClaims
    iapply (osClaims_append L _ _).2
    isplitl [H1]
    · iapply dirClL_claims; iexact H1
    · iapply dirClL_claims; iexact H2
  · iintro ⟨H1, H2⟩
    unfold dataCl dataSubClaims
    icases H2 with ⟨H2, H3⟩
    iapply (osClaims_append L _ _).2
    isplitl [H1 H2]
    · iapply (osClaims_append L _ _).2
      isplitl [H1]
      · iapply dirClL_claims; iexact H1
      · iapply dirClL_claims; iexact H2
    · unfold osClaims
      simp only [BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
      iframe H3
      iapply BigSepL.bigSepL_nil.2; iempintro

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
    rw [List.nil_append]
    iframe Hr
    isplitr
    · ipureintro; intro i hi; cases hi
    unfold touchLeft; ileft; ipureintro; rw [hcur, hn]
  · have hiD : i ∉ D := fun hm => hD i hm hi
    iintro Hr
    icases crashRest_take_bare Q _ _ D tt V' i hiD $$ Hr with ⟨%fo, %hfo, Hf, Hr⟩
    obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hfo ⟨j, go!".touch", hi⟩)
    iexists [i]
    rw [List.singleton_append]
    iframe Hr
    isplitr
    · ipureintro; intro i' hi'; rw [List.mem_singleton.1 hi']; exact hi
    unfold touchLeft; iright; iexists i
    isplitr
    · ipureintro; rw [hcur, hi]
    irevert Hf; simp only [fileStartO]; iintro Hf
    iapply WalFs.osFileStart_trFile L' i f
    iapply (fileStart_eq (L := L') i f).1
    iexact Hf

/-- (M5 (ii) option (B), 2026-12-11) **A probe name after a crash, whatever it holds**: `touch_crash` without its
premise that `.touch` is nothing or a file; a directory there is `touchLeftD`'s other arm (no file taken). -/
theorem touch_crashD (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (j : Ino) (h' : NamesH) (hcur : h'.cur !! go!".touch" = V'.now.entry j go!".touch")
    (hD : ∀ i ∈ D, V'.now.entry j go!".touch" ≠ some (.file i)) :
    crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ⊢
      ∃ D1 : List Ino, ⌜∀ i ∈ D1, V'.now.entry j go!".touch" = some (.file i)⌝ ∗
        touchLeftD (hG := ⟨G, L'⟩) h' ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D1 ++ D) tt V' := by
  rcases hen : V'.now.entry j go!".touch" with _ | (i | J')
  · iintro Hr
    icases touch_crash Q L L' D tt V' j h' hcur (.inl hen) hD $$ Hr with ⟨%D1, %hD1, Ht, Hr⟩
    iexists D1
    iframe Hr
    isplitr
    · ipureintro; rw [← hen]; exact hD1
    unfold touchLeftD; ileft; iexact Ht
  · iintro Hr
    icases touch_crash Q L L' D tt V' j h' hcur (.inr ⟨i, hen⟩) hD $$ Hr
      with ⟨%D1, %hD1, Ht, Hr⟩
    iexists D1
    iframe Hr
    isplitr
    · ipureintro; rw [← hen]; exact hD1
    unfold touchLeftD; ileft; iexact Ht
  · iintro Hr
    iexists []
    rw [List.nil_append]
    iframe Hr
    isplitr
    · ipureintro; intro i hi; cases hi
    unfold touchLeftD; iright; iexists J'; ipureintro; rw [hcur, hen]

theorem bigSepL_take {Φ : Ino → IProp GF} {l : List Ino} {x : Ino} (hx : x ∈ l) :
    ([∗list] j ∈ l, Φ j) ⊢ Φ x ∗ [∗list] j ∈ l.erase x, Φ j :=
  (BigSepL.bigSepL_perm (List.perm_cons_erase hx)).1.trans BigSepL.bigSepL_cons.1

/-- **Another root's call permission**, out of what the WAL area's crash boot gives back. -/
theorem permRest_take (L : GooseLocalGS GF) (R : Roots) (r d : GoString) (jd : Ino) (hR : RootsOk R)
    (hd : (d, jd) ∈ R) (hne : d ≠ r) :
    ([∗map] r' ↦ _u ∈ GMap.delete r (GMap.delete [] (permMap R)), osCallPerm (L := L) r' 1) ⊢
      osCallPerm (L := L) (callKey R d) 1 ∗
        [∗map] r' ↦ _u ∈ GMap.delete d (GMap.delete r (GMap.delete [] (permMap R))), osCallPerm (L := L) r' 1 := by
  rw [callKey_eq hR hd (.inl rfl)]
  have hne0 : ([] : GoString) ≠ d := by
    obtain ⟨cs, hcs, -, hrc⟩ := (hR.2.2 _ hd).1
    intro h0
    rw [← h0] at hrc
    cases cs with
    | nil => exact hcs rfl
    | cons c cs => simp [joinPath] at hrc
  have hl : GMap.delete r (GMap.delete [] (permMap R)) !! d = some () := by
    rw [GMap.lookup_delete_ne _ (Ne.symm hne), GMap.lookup_delete_ne _ hne0]
    exact permMap_lookup R d (.inr ⟨jd, hd⟩)
  exact (BigSepM.bigSepM_delete (Φ := fun r' (_ : Unit) => osCallPerm (L := L) r' 1) hl).1

/-- (hF0e S3, 2026-12-06) **The slot's halves of the data directory's claims at the backend flag `e`** (`dataSubRow`'s):
`dataCl`, but from the backend's move on (`e = true`) the snapshot directory's claim leaves out the name `db`. -/
def dataClE (e : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) : List (Claim × DFrac) :=
  match e with
  | false => dataCl jd cd ms
  | true =>
    match ms with
    | some (jm, cm, some (js, hs)) => dirClL jd cd ++ dirClL jm cm ++
        [((js, .except [go!"db"], hs), DFrac.own (1 : Qp).half)]
    | _ => dataCl jd cd ms

theorem dataClE_hs (e : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ((dataClE e jd cd ms).map (·.1)).map (·.2.2) = dataHs cd ms := by
  cases e
  · exact dataCl_hs jd cd ms
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · exact dataCl_hs jd cd none
  · exact dataCl_hs jd cd (some (jm, cm, none))
  · simp only [dataClE, dataHs, List.map_append, dirClL_hs]; rfl

theorem dataClE_claims (L : GooseLocalGS GF) (e : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half cd ∗
      dataSubRow (hG := ⟨G, L⟩) e (1 : Qp).half ms ⊢ osClaims L (dataClE e jd cd ms) := by
  cases e
  · exact dataCl_claims L jd cd ms
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · exact dataCl_claims L jd cd none
  · exact dataCl_claims L jd cd (some (jm, cm, none))
  · iintro ⟨H1, H2⟩
    unfold dataClE dataSubRow
    icases H2 with ⟨H2, H3⟩
    iapply (osClaims_append L _ _).2
    isplitl [H1 H2]
    · iapply (osClaims_append L _ _).2
      isplitl [H1]
      · iapply dirClL_claims; iexact H1
      · iapply dirClL_claims; iexact H2
    · unfold osClaims
      simp only [BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
      iframe H3
      iapply BigSepL.bigSepL_nil.2; iempintro

/-- Two roots of one name are one (`RootsOk`'s distinct names). -/
theorem roots_fst_inj {R : List (GoString × Ino)} (h : (R.map (·.1)).Nodup) {a : GoString} {j j' : Ino}
    (ha : (a, j) ∈ R) (hb : (a, j') ∈ R) : j = j' := by
  induction R with
  | nil => cases ha
  | cons x R ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    · rw [← e] at e'; cases e'; rfl
    · subst e; exact (h.1 (List.mem_map_of_mem (f := fun x => x.fst) hb')).elim
    · subst e'; exact (h.1 (List.mem_map_of_mem (f := fun x => x.fst) ha')).elim
    · exact ih h.2 ha' hb'

/-- (hF0e S3) **The name `db` of the snapshot directory `js` at the new generation**, over the crashed tree
(`snapLeft0`'s `db` row): absent, or a file left as `dbLeftK` says (hNS H7, N4 (d)). -/
def dbLeftAt (L' : GooseLocalGS GF) (V' : Hist) (js : Ino) (blank : Bool) : IProp GF :=
  iprop(⌜V'.now.entry js go!"db" = none⌝ ∨
    ∃ i, ⌜V'.now.entry js go!"db" = some (.file i)⌝ ∗ dbLeftK (hG := ⟨G, L'⟩) i blank)

/-- (hF0e S3) **The `db` step of the data directory's crash** (`dataLeft0_crashG`'s parameter, at the slot's data row
`ms`, committed bound `n`, backend flag `e`, over the `db` row `P`): once the crash found the snapshot directory `js`
(below `jd`'s `member`; its claim's history `hs`, whose entries below `n` the kept set `K` keeps; before the backend's
move, the crashed `db` as `hs` has it), from `P` and the crash rest with the probes' files `Dt` taken (before the move,
none of them nor of `D` the crashed `db`): `db` at the new generation (`dbLeftAt`), with its file taken. -/
def DbStep (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (E : CoPset) (jd : Ino)
    (ms : DataSub) (n : Nat) (e blank : Bool) (P : IProp GF) (D : List Ino) : Prop :=
  ∀ (jm js : Ino) (hm : DirCl) (hs : NamesH) (K : Nat → Prop) (Dt : List Ino),
    ms = some (jm, hm, some (js, hs)) → (∀ y x X, (y, x, X) ∈ hs.ents → y < n → K y) →
    V'.now.entry jd go!"member" = some (.dir jm) → V'.now.entry jm go!"snap" = some (.dir js) →
    (e = false → V'.now.entry js go!"db" = hs.valAfter js K go!"db") →
    (hs.valAfter js K go!"db" = none ∨ ∃ i, hs.valAfter js K go!"db" = some (.file i)) →
    (e = false → ∀ i ∈ Dt ++ D, V'.now.entry js go!"db" ≠ some (.file i)) →
    ⊢ P -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (Dt ++ D) true V' ={E}=∗
      ∃ D4 : List Ino, dbLeftAt L' V' js blank ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D4 ++ (Dt ++ D)) true V'

theorem DbStep.mono {Q : OsState → OsState → Prop} {L L' : GooseLocalGS GF} {V' : Hist} {E : CoPset} {jd : Ino}
    {ms : DataSub} {n : Nat} {e blank : Bool} {P P' : IProp GF} {D : List Ino} (hP : P' ⊢ P)
    (h : DbStep Q L L' V' E jd ms n e blank P D) : DbStep Q L L' V' E jd ms n e blank P' D := by
  intro jm js hm hs K Dt h1 h2 h3 h4 h5 h6 h7
  iintro HP Hr
  ihave HP := hP $$ HP
  iapply h jm js hm hs K Dt h1 h2 h3 h4 h5 h6 h7 $$ HP Hr

variable [lctx : GoLocalContext] [go.BasicIntoValInj] [sem : go.Semantics] in
/-- (hF0e S3, 2026-12-06) **The data directory at a first start's crash, at either backend flag** (`dataLeft0_crash`
generalized): the slot's claims at the backend flag `e` (`dataSubRow`: from the move on, the snapshot directory's
without `db`), and the `db` name given by the step `hstep` from the row `P` (before the move, the row's `dbKeepF`:
`dbStep_false`; from it on, the backend's crash, already taken). The files `D` taken before: no probe under the data
directory, and before the backend's move nothing under it. -/
theorem dataLeft0_crashG (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (V' : Hist)
    (R : Roots) (r rd : GoString) (jr jd : Ino) (hd : DirCl) (ms : DataSub) (n : Nat) (e blank : Bool)
    (P : IProp GF) (E : CoPset) (hE : ↑osShN ⊆ E) (hV2 : V'.2 = []) (hw : TreeWf R V'.now) (hr : (r, jr) ∈ R)
    (hrd : (rd, jd) ∈ R) (hne : jd ≠ jr) (hH : dataLeftH jd hd ms n blank)
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → (b ≠ go!"db" ∨ e = false) →
      V'.now.entry j b ≠ some (.file i))
    (hstep : DbStep Q L L' V' E jd ms n e blank P D) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D true V' -∗
      DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half hd -∗
      dataSubRow (hG := ⟨G, L⟩) e (1 : Qp).half ms -∗ osCommitLb (L := L) n -∗ P -∗
      ([∗list] j ∈ WalFs.bootRest V'.now jr,
        osNames (L := L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) ={E}=∗
      ∃ D1 : List Ino, osNames (L := L') jd (.except []) (DFrac.own 1) (namesOf V' jd (.except [])) ∗
        dataLeft0 (hG := ⟨G, L'⟩) (namesOf V' jd (.except [])) blank ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D1 ++ D) true V' := by
  iintro #Hsi Hr Hd Hsub #Hlb Hdb Hall
  ihave Hcl := dataClE_claims L e jd hd ms $$ [Hd Hsub]
  · iframe Hd Hsub
  imod crashRest_region' Q L L' D true V' R (dataClE e jd hd ms) n E hE $$ Hsi Hr Hcl Hlb with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have hP := hH K (fun c hc y x X hy hlt => by
    rw [← dataClE_hs e jd hd ms] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact hK2 c0 hc0 y x X hy hlt)
  have eD : ∀ b, V'.now.entry jd b = hd.val jd K b :=
    dirClL_val V'.now.entry jd hd K _ (fun x hx => by
      cases e <;> rcases ms with _ | ⟨jm, hm, _ | ⟨js, hs⟩⟩ <;> simp [dataClE, dataCl, hx]) hK3
  obtain ⟨hn1, ht1, hm1⟩ := hP
  icases bigSepL_take (mem_bootRest_desc hw hr hrd hne .refl) $$ Hall with ⟨Hjd, Hall⟩
  icases touch_crash Q L L' D true V' jd (namesOf V' jd (.except [])) (namesOf_except_cur V' jd _)
    (by rw [eD]; exact ht1) (fun i hi => hD i hi jd _ .refl (.inl (by decide))) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  rcases hm1 with ⟨hmn, hb⟩ | ⟨jm, hm, ss, rfl, hmem, hn2, ht2, hs2⟩
  · imodintro
    iexists D1
    iframe Hjd Hr
    unfold dataLeft0
    isplitr [Ht1]
    · ipureintro; intro b hb; rw [namesOf_except_cur, eD] at hb; exact hn1 b hb
    iframe Ht1
    ileft; ipureintro; exact ⟨by rw [namesOf_except_cur, eD]; exact hmn, hb⟩
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hmem
  have hjm : jm ≠ jd := named_ne_root hw hrd hem
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hem
  have eM : ∀ b, V'.now.entry jm b = hm.val jm K b :=
    dirClL_val V'.now.entry jm hm K _ (fun x hx => by
      cases e <;> rcases ss with _ | ⟨js, hs⟩ <;> simp [dataClE, dataCl, hx]) hK3
  icases bigSepL_take ((List.mem_erase_of_ne hjm).2 (mem_bootRest_desc hw hr hrd hne tDm)) $$ Hall
    with ⟨Hjm, Hall⟩
  icases touch_crash Q L L' (D1 ++ D) true V' jm (namesOf V' jm (.except [])) (namesOf_except_cur V' jm _)
    (by rw [eM]; exact ht2) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjm.symm)
      · exact hD i h jm _ tDm (.inl (by decide))) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  rcases hs2 with ⟨hsn, hb⟩ | ⟨js, hs, rfl, hsnap, hn3, ht3, hdb3, hdir3⟩
  · imodintro
    iexists D2 ++ D1
    rw [List.append_assoc]
    iframe Hjd Hr
    unfold dataLeft0
    isplitr [Ht1 Ht2 Hjm]
    · ipureintro; intro b hb; rw [namesOf_except_cur, eD] at hb; exact hn1 b hb
    iframe Ht1
    iright; iexists jm, namesOf V' jm (.except [])
    isplitr [Ht2 Hjm]
    · ipureintro; exact ⟨by rw [namesOf_except_cur, eD]; exact hmem, namesOf_nil_settled V' hV2 jm _⟩
    iframe Hjm
    unfold memberLeft0
    isplitr [Ht2]
    · ipureintro; intro b hb; rw [namesOf_except_cur, eM] at hb; exact hn2 b hb
    iframe Ht2
    ileft; ipureintro; exact ⟨by rw [namesOf_except_cur, eM]; exact hsn, hb⟩
  have hes : V'.now.entry jm go!"snap" = some (.dir js) := by rw [eM]; exact hsnap
  have hjsd : js ≠ jd := named_ne_root hw hrd hes
  have hjsm : js ≠ jm := by
    intro e
    rw [e] at hes
    exact hjm (hw.2.2.2.2 _ _ _ _ _ hem hes).1.symm
  have tDs : WalFs.TDesc V'.now jd js := .step jm _ js tDm hes
  have hjsc : (js, (match e with | false => NameSet.except [] | true => NameSet.except [go!"db"]), hs) ∈
      (dataClE e jd hd (some (jm, hm, some (js, hs)))).map (·.1) := by
    cases e <;> simp [dataClE, dataCl]
  have eS : ∀ b, (b ≠ go!"db" ∨ e = false) → V'.now.entry js b = hs.valAfter js K b := by
    intro b hb
    refine hK3 _ hjsc b ?_
    cases e
    · simp [NameSet.Mem]
    · simpa [NameSet.Mem] using hb
  icases bigSepL_take ((List.mem_erase_of_ne hjsm).2 ((List.mem_erase_of_ne hjsd).2
    (mem_bootRest_desc hw hr hrd hne tDs))) $$ Hall with ⟨Hjs, -⟩
  icases touch_crash Q L L' (D2 ++ (D1 ++ D)) true V' js (namesOf V' js (.except []))
    (namesOf_except_cur V' js _) (by rw [eS _ (.inl (by decide))]; exact ht3) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD2 i h) (.inl hjsm.symm)
      rcases List.mem_append.1 h with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjsd.symm)
      · exact hD i h js _ tDs (.inl (by decide))) $$ Hr with ⟨%D3, %hD3, Ht3, Hr⟩
  have hsnapC : (namesOf V' jm (.except [])).cur !! go!"snap" = some (.dir js) := by
    rw [namesOf_except_cur]; exact hes
  have hdirC : ∀ (b : GoString) (K' : Nat → Prop) (J' : Ino), (NameSet.except snap.snapDirNames).Mem b →
      (namesOf V' js (.except [])).valAfter js K' b ≠ some (.dir J') := by
    intro b K' J' hb
    have hbd : b ≠ go!"db" := by
      rintro rfl; simp [NameSet.Mem, snap.snapDirNames] at hb
    rw [namesOf_nil_settled V' hV2 js _ K' b, namesOf_except_cur, eS b (.inl hbd)]
    exact hdir3 b J' hb
  have hnC : namesIn (namesOf V' js (.except [])) [go!".touch", go!"db"] := by
    intro b hb
    rw [namesOf_except_cur] at hb
    by_cases hbd : b = go!"db"
    · subst hbd; simp
    · rw [eS b (.inl hbd)] at hb; exact hn3 b hb
  have hnot : e = false → ∀ i ∈ (D3 ++ (D2 ++ D1)) ++ D, V'.now.entry js go!"db" ≠ some (.file i) := by
    intro he0 i hi
    rcases List.mem_append.1 hi with h | h
    · rcases List.mem_append.1 h with h | h
      · exact file_ne_of_ne hw (hD3 i h) (.inr (by decide))
      rcases List.mem_append.1 h with h | h
      · exact file_ne_of_ne hw (hD2 i h) (.inl hjsm.symm)
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjsd.symm)
    · exact hD i h js _ tDs (.inr he0)
  irevert Hr
  rw [show D3 ++ (D2 ++ (D1 ++ D)) = (D3 ++ (D2 ++ D1)) ++ D by simp]
  iintro Hr
  imod hstep jm js hm hs K (D3 ++ (D2 ++ D1)) rfl (fun y x X hy hlt => hK2 _ hjsc y x X hy hlt) hem hes
    (fun he0 => eS _ (.inr he0)) hdb3 hnot $$ Hdb Hr with ⟨%D4, Hdbl, Hr⟩
  imodintro
  iexists D4 ++ (D3 ++ (D2 ++ D1))
  irevert Hr
  simp only [List.append_assoc]
  iintro Hr
  iframe Hjd Hr
  unfold dataLeft0
  isplitr [Ht1 Ht2 Ht3 Hjm Hjs Hdbl]
  · ipureintro; intro b hb; rw [namesOf_except_cur, eD] at hb; exact hn1 b hb
  iframe Ht1
  iright; iexists jm, namesOf V' jm (.except [])
  isplitr [Ht2 Ht3 Hjm Hjs Hdbl]
  · ipureintro; exact ⟨by rw [namesOf_except_cur, eD]; exact hmem, namesOf_nil_settled V' hV2 jm _⟩
  iframe Hjm
  unfold memberLeft0
  isplitr [Ht2 Ht3 Hjs Hdbl]
  · ipureintro; intro b hb; rw [namesOf_except_cur, eM] at hb; exact hn2 b hb
  iframe Ht2
  iright; iexists js, namesOf V' js (.except [])
  isplitr [Ht3 Hjs Hdbl]
  · ipureintro
    refine ⟨hsnapC, namesOf_nil_settled V' hV2 js _, ?_⟩
    simp [Fs.namesOf, hV2]
  iframe Hjs
  unfold snapLeft0
  isplitr [Ht3 Hdbl]
  · ipureintro; exact hnC
  iframe Ht3
  isplitl [Hdbl]
  · iunfold dbLeftAt at Hdbl
    icases Hdbl with (%h0 | ⟨%i, %hi, Hdbl⟩)
    · ileft; ipureintro; rw [namesOf_except_cur]; exact h0
    · iright; iexists i; iframe Hdbl; ipureintro; rw [namesOf_except_cur]; exact hi
  ipureintro; exact hdirC

variable [lctx : GoLocalContext] [go.BasicIntoValInj] [sem : go.Semantics] in
/-- (hF0e S3) **The `db` step before the backend's move**: the row's `dbKeepF` crashes (`dbKeepF_crash`). (hNS H7, N4
T4 rev. 2, 2026-12-08) Or its opened arm `dbOpenF` (`dbOpenF_crash`, an update: with `crashed` of the old generation
beside the row, over bbolt's crash premise `hQ`, at the mask `⊤`). -/
theorem dbStep_false (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) [semL : @go.Semantics _ L.goose_go_local_context _]
    [bsemL : @go_etcd_io.etcd.server.v3.storage.backend.Assumptions _ _ L.goose_go_local_context _] (V' : Hist) (jd : Ino)
    (ms : DataSub) (n : Nat) (blank : Bool) (Dd : bbolt.Data) (γc γo γk : GName) (D : List Ino) :
    DbStep Q L L' V' ⊤ jd ms n false blank
      iprop(dataDbRow (hG := ⟨G, L⟩) false ms n blank Dd γc γo γk ∗ crashed (hC := L.goose_crashGS)) D := by
  intro jm js hm hs K Dt hms hK _ _ eSdb hdb3 hnot
  subst hms
  have eS := eSdb rfl
  have hnot := hnot rfl
  iintro ⟨Hdb, #Hcr⟩ Hr
  rcases hdb3 with hdn | ⟨i, hdi⟩
  · imodintro
    iexists []
    rw [List.nil_append]
    iframe Hr
    unfold dbLeftAt
    ileft; ipureintro; rw [eS]; exact hdn
  have hent : V'.now.entry js go!"db" = some (.file i) := by rw [eS]; exact hdi
  have hdbe : dataDbRow (hG := ⟨G, L⟩) false (some (jm, hm, some (js, hs))) n blank Dd γc γo γk ⊢
      (⌜dbDurOk js hs n⌝ ∗ dbKeepF (G := G) (L := L) js hs n blank Dd ∗
          dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino)) ∨
        (⌜blank = false⌝ ∗ dbOpenF (hG := ⟨G, L⟩) js hs n γc γo) := by
    unfold dataDbRow; exact .rfl
  icases hdbe $$ Hdb with (⟨-, Hdb, -⟩ | ⟨%hb, Hdb⟩)
  · icases dbKeepF_crash Q L L' (Dt ++ D) true V' js hs n blank Dd K i hK hent hdi (fun hm' => hnot i hm' hent)
      $$ Hr Hdb with ⟨Hdbl, Hr⟩
    imodintro
    iexists [i]
    rw [List.singleton_append]
    iframe Hr
    unfold dbLeftAt
    iright; iexists i; iframe Hdbl; ipureintro; exact hent
  · subst hb
    imod dbOpenF_crash Q hQ L L' (Dt ++ D) V' js hs n γc γo K i hK hent hdi (fun hm' => hnot i hm' hent)
      $$ Hr Hdb Hcr with ⟨Hdbl, Hr⟩
    imodintro
    iexists [i]
    rw [List.singleton_append]
    iframe Hr
    unfold dbLeftAt
    iright; iexists i; iframe Hdbl; ipureintro; exact hent

variable [lctx : GoLocalContext] [go.BasicIntoValInj] [sem : go.Semantics] in
/-- (B4 S22) **The data directory at a first start's crash**: from the slot's halves of the data directory's claims
(in `dataLeftH`'s shape at the committed bound `n`), its `db` row before the backend's move, the old generation's
shared mode, the crash rest (the files `D` taken, none under the data directory) and the new generation's whole claims
on the directories the WAL area gives back: the new generation's whole claim on the data directory's names, settled
leftovers of a first start (`dataLeft0`) at the same `blank`, and the crash rest with the probes' and `db`'s files
taken. (hF0e S3: `dataLeft0_crashG` at `e = false`, with `dbStep_false`.) (hNS H7, N4 T4 rev. 2: with `crashed` and
bbolt's crash premise, at `⊤`; N2 B2: the data directory's claims a `DirCl`.) -/
theorem dataLeft0_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) [semL : @go.Semantics _ L.goose_go_local_context _]
    [bsemL : @go_etcd_io.etcd.server.v3.storage.backend.Assumptions _ _ L.goose_go_local_context _] (D : List Ino) (V' : Hist)
    (R : Roots) (r rd : GoString) (jr jd : Ino) (hd : DirCl) (ms : DataSub) (n : Nat) (blank : Bool)
    (Dd : bbolt.Data) (γc γo γk : GName) (hV2 : V'.2 = []) (hw : TreeWf R V'.now) (hr : (r, jr) ∈ R)
    (hrd : (rd, jd) ∈ R) (hne : jd ≠ jr) (hH : dataLeftH jd hd ms n blank)
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D true V' -∗
      DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half hd -∗
      dataSubClaims (hG := ⟨G, L⟩) (1 : Qp).half ms -∗ osCommitLb (L := L) n -∗
      iprop(dataDbRow (hG := ⟨G, L⟩) false ms n blank Dd γc γo γk ∗ crashed (hC := L.goose_crashGS)) -∗
      ([∗list] j ∈ WalFs.bootRest V'.now jr,
        osNames (L := L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) ={⊤}=∗
      ∃ D1 : List Ino, osNames (L := L') jd (.except []) (DFrac.own 1) (namesOf V' jd (.except [])) ∗
        dataLeft0 (hG := ⟨G, L'⟩) (namesOf V' jd (.except [])) blank ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D1 ++ D) true V' :=
  dataLeft0_crashG Q L L' D V' R r rd jr jd hd ms n false blank _ ⊤ (by simp) hV2 hw hr hrd hne hH
    (fun i hi j b hj _ => hD i hi j b hj) (dbStep_false Q hQ L L' V' jd ms n blank Dd γc γo γk D)

end claims

end EtcdGrove
end Perennial

end
