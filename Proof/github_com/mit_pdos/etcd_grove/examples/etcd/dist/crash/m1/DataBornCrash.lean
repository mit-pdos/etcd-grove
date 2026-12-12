/- Lean-first (no Rocq counterpart).

**The born data store's crash law** (K3 rows D1, D10; I-B, I-L, I-S; the (c) step of D1's plan, kveq HANDOFF
"2026-12-12 (late)"): `dataStoreR_crash.spec` at the born store `dataStoreB` (`DataBorn.lean`), for every sub-state
(`BornPh`) and the crashed disjunct. Each arm's crash lands in K1's `dataAbsCrash`:

* `rest`: the directory crosses unchanged (`restDB_crash`); `dcur = d' = d`;
* `ropen`, `run`: the backend's crash record `(Dl, Dn)` leaves `D' ∈ {Dl, Dn}` (`bkRecAt_crash`, `runB_crash`);
  `dcur = daCur d Dl Dn`, `d' = daRest d Dl D'` (`dataAbsCrash_keep`: the provenance kept with the durable data, `none`
  for the pending commit's);
* `ren j`: the rename of `<j>.snap.db` onto `db` is kept or lost whole; `dcur = d`, `d'` the directory without the
  rename (`dataAbsCrash`'s first case) or with it done (`daRestRen`, its third case).

This file: the pure assembly of K1's slice `MOk` at the crash (from the frozen state's slice, the payload's committed
bound and the records' certificates turned into stored-index bounds), then the arms.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataCrashR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRawRevive

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Skel.Model (Img MOk)

/-! ## The slice at the crash (pure) -/

section pure
variable [GooseExts] {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)

/-- **A record below the durable data's index is safe at the crash record** (I-S, `dbOK`'s first case): the stored
index only grows from the durable to the pending data. -/
theorem dbOK_daCur_of_le (d : DA) {Dl Dn : backend.Data} {j : Nat}
    (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)) (hj : j ≤ uint.nat (metaIdx Dl)) :
    Skel.Model.dbOK (skelPB Conf confAt) (dataAOfR confOf (daCur d Dl Dn)) j := by
  left
  intro D hD
  rcases hD with h | h
  · simp [daCur] at h; subst h; exact hj
  · by_cases he : Dn = Dl
    · simp [daCur, he] at h
    · simp [daCur, he] at h; subst h; show j ≤ uint.nat (metaIdx Dn); omega

/-- A received image held by `d` is held at the crash record. -/
theorem dbOK_daCur_of_snap (d : DA) (Dl Dn : backend.Data) {j : Nat} {D : backend.Data}
    (hj : d.snaps.lookup j = some D) :
    Skel.Model.dbOK (skelPB Conf confAt) (dataAOfR confOf (daCur d Dl Dn)) j :=
  .inr ⟨dataOfR confOf D, by simp [daCur, hj]⟩

/-- **`MOk` at the crash record of an open backend** (D10's reassembly, `MOk_of_backendHalf`; the `ropen` and `run`
arms, and `rest` at `Dl = Dn = D0`): from the frozen state's slice at `C` (no pending data, no rename, `db = D0`), a
longer committed bound `C'` of which both data are images, the stored index not decreasing from `D0` through `Dl` to
`Dn`, and each new record `j ∈ A2` below `Dl`'s index or a received image. -/
theorem MOk_bornKeep (d : DA) {C C' : List LogEntry} {A A2 : List Nat} {D0 Dl Dn : backend.Data}
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) A)
    (hren : d.ren = none) (hdb : d.db = some D0) (hCC : C <+: C')
    (hl : Img (skelPB Conf confAt) C' (dataOfR confOf Dl)) (hn : Img (skelPB Conf confAt) C' (dataOfR confOf Dn))
    (h0l : uint.nat (metaIdx D0) ≤ uint.nat (metaIdx Dl)) (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn))
    (h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx Dl) ∨ ∃ D, d.snaps.lookup j = some D) :
    MOk (P := skelPB Conf confAt) C' (dataAOfR confOf (daCur d Dl Dn)) (A ++ A2) := by
  obtain ⟨⟨-, hBs⟩, hc, -, hS, -⟩ := hM
  refine MOk_of_backendHalf confOf d C' (A ++ A2) hl hn (fun j D h => ?_) (fun j hj => ?_) (fun k hk => ?_)
  · have h' : (dataAOfR (confAt := confAt) confOf d).snaps j = some D := by simpa [daCur] using h
    exact ⟨Skel.Model.Img_prefix hCC (hBs j D h'), hc j D h'⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · rcases hS j hA with hall | ⟨D, hD⟩
      · have := hall (dataOfR confOf D0) (.inl (by simp [hdb]))
        exact dbOK_daCur_of_le confOf d hln (by simp only [dataOfR] at this; omega)
      · exact .inr ⟨D, by simpa [daCur] using hD⟩
    · rcases h2 j hA2 with h | ⟨D, hD⟩
      · exact dbOK_daCur_of_le confOf d hln h
      · exact dbOK_daCur_of_snap confOf d Dl Dn hD
  · simp [daCur, hren] at hk

/-- `daCur` at one data that is already `db` with nothing pending is the state itself. -/
theorem daCur_self {d : DA} {D : backend.Data} (hdb : d.db = some D) (hp : d.pend = none) : daCur d D D = d := by
  rw [daCur_same]; cases d; simp_all

/-- **`MOk` during the rename of `j`** (the `ren j` arm; `dcur = d`): the frozen slice at a longer bound, with each new
record `j' ∈ A2` below the durable data's index or a received image, and at most the rename's index or received
(`MOk`'s rename clause). -/
theorem MOk_bornRen (d : DA) {C C' : List LogEntry} {A A2 : List Nat} {Dn : backend.Data} {j : Nat}
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) A)
    (hp : d.pend = none) (hren : d.ren = some j) (hdb : d.db = some Dn) (hCC : C <+: C')
    (h2 : ∀ j' ∈ A2, (j' ≤ uint.nat (metaIdx Dn) ∨ ∃ D, d.snaps.lookup j' = some D) ∧
      (j' ≤ j ∨ ∃ D, d.snaps.lookup j' = some D)) :
    MOk (P := skelPB Conf confAt) C' (dataAOfR confOf d) (A ++ A2) := by
  obtain ⟨hB, hc, hne, hS, hR⟩ := Skel.Model.MOk_prefix hCC hM
  refine ⟨hB, hc, hne, fun j' hj => ?_, fun k hk => ⟨(hR k hk).1, fun j' hj => ?_⟩⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · exact hS j' hA
    · rcases (h2 j' hA2).1 with h | ⟨D, hD⟩
      · left
        intro D hD
        rcases hD with h' | h'
        · simp [hdb] at h'; subst h'; exact h
        · simp [hp] at h'
      · exact .inr ⟨dataOfR confOf D, by simp [hD]⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · exact (hR k hk).2 j' hA
    · have hk' : k = j := by simp [hren] at hk; exact hk.symm
      subst hk'
      rcases (h2 j' hA2).2 with h | ⟨D, hD⟩
      · exact .inl h
      · exact .inr ⟨dataOfR confOf D, by simp [hD]⟩

/-- **A crash at rest is K1's first case** (no pending data, no rename): `d` itself. -/
theorem dataAbsCrash_rest {d : DA} (hp : d.pend = none) (hr : d.ren = none) :
    Skel.Model.dataAbsCrash (skelPB Conf confAt) (dataAOfR confOf d) (dataAOfR confOf d) := by
  left; simp [dataAOfR, hp, hr]

/-- **A crash that loses the rename is K1's first case**: `d` without the rename. -/
theorem dataAbsCrash_renLost {d : DA} (hp : d.pend = none) :
    Skel.Model.dataAbsCrash (skelPB Conf confAt) (dataAOfR confOf d) (dataAOfR confOf { d with ren := none }) := by
  left; simp [dataAOfR, hp]

/-- **`MOk` at rest** (the `rest` arm; `dcur = d`): the frozen slice, with each new record `j ∈ A2` below the stored
data's index or a received image. -/
theorem MOk_bornRest (d : DA) {C : List LogEntry} {A A2 : List Nat} {D0 : backend.Data}
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) A)
    (hp : d.pend = none) (hren : d.ren = none) (hdb : d.db = some D0)
    (h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx D0) ∨ ∃ D, d.snaps.lookup j = some D) :
    MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) (A ++ A2) := by
  obtain ⟨hB, hc, hne, hS, hR⟩ := hM
  refine ⟨hB, hc, hne, fun j' hj => ?_, fun k hk => by simp [hren] at hk⟩
  rcases List.mem_append.1 hj with hA | hA2
  · exact hS j' hA
  · rcases h2 j' hA2 with h | ⟨D, hD⟩
    · left
      intro D hD
      rcases hD with h' | h'
      · simp [hdb] at h'; subst h'; exact h
      · simp [hp] at h'
    · exact .inr ⟨dataOfR confOf D, by simp [hD]⟩

end pure

/-! ## A record's certificate against the floor (I-S) -/

section cert
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A record's certificate against the floor's authority** (I-S; `srvSnapSd`, `SDK`): record `j` is at most the
floor `f` (record 0, or the floor's lower bound), or its `.snap.db` is saved in the snapshot map `γs`. -/
theorem SDK_floor (γs γf : GName) (f j : Nat) :
    ⊢ Robust.SDK (bkImage.srvSnapSd γs γf) j -∗ monoNatAuthOwn (GF := GF) γf 1 f -∗
      monoNatAuthOwn γf 1 f ∗ (⌜j ≤ f⌝ ∨ ∃ x : w64, ⌜uint.nat x = j⌝ ∗ snapSaved γs x) := by
  iintro Hs Ha
  iunfold Robust.SDK at Hs
  icases Hs with (%h0 | ⟨%x, %hx, #Hx⟩)
  · iframe Ha; ileft; ipureintro; omega
  · iunfold bkImage.srvSnapSd at Hx
    icases Hx with (#Hx | #Hx)
    · iframe Ha; iright; iexists x; iframe Hx; ipureintro; exact hx
    · ihave %h := monoNatLbOwn_valid γf 1 f (uint.nat x) $$ Ha Hx
      iframe Ha; ileft; ipureintro; omega

end cert

/-! ## The rename's two names across the crash (the `ren j` arm) -/

section ren
open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The recovery's rename across the crash** (`storage/backend.go:70`, `os.Rename(<j>.snap.db, db)`; I-S): the
source's half claim at the rename's history with its crash promise (`bornRenSrc`) and `db`'s (`Robust.dataRenName`, the
same entry `er` at `xr`), read against one kept set (`Robust.crashLeaves_ren_pair`), keep or lose the rename whole:
lost, `<j>.snap.db` names the image's file `is` again and `db` the old file `i0`; kept, the source is gone and `db`
names `is`. The source's half claim is given back (the revival's kit). -/
theorem bornRen_pairCrash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataNU) (R : Roots) (j : Nat) (js i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) :
    ⊢ osSharedInv (L := atCtxD L) R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
      bornRenSrc c L j js is xr er -∗ Robust.dataRenName (hG := ⟨G, atCtxD L⟩) js i0 is xr er ={⊤}=∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ∗
      ∃ k : w64, ⌜uint.nat k = j ∧
        ((V'.now.entry js (snap.snapDBName k) = some (.file is) ∧ V'.now.entry js go!"db" = some (.file i0)) ∨
          (V'.now.entry js (snap.snapDBName k) = none ∧ V'.now.entry js go!"db" = some (.file is)))⌝ ∗
      ∃ hs : NamesH, osNames (L := atCtxD L) js (.only [snap.snapDBName k]) (DFrac.own (1 : Qp).half) hs := by
  iintro #Hsi Hr Hsrc Hdb
  iunfold bornRenSrc at Hsrc
  icases Hsrc with ⟨%k, %b, %h, ⟨%hk, %hpe, %hb, -, %hws⟩, Hns, #Hncs⟩
  have hbk : b = snap.snapDBName k := by
    rw [bootSnap.snapDBPath_child] at hpe
    exact (snapCrash.child_inj (snap.snapDBName_nameOk k) hb hpe).2.symm
  subst hbk
  iunfold Robust.dataRenName at Hdb
  icases Hdb with ⟨-, %h1, Hnd, -, %h0, %cd, ⟨%he, %hcd, %hwd⟩, #Hnc0⟩
  subst he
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
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dx tt V' R
      [((js, .only [snap.snapDBName k], h.log xr er (GMap.delete (snap.snapDBName k) h.cur)),
          DFrac.own (1 : Qp).half),
        ((js, .only [go!"db"], h0.log xr er cd), DFrac.own (1 : Qp).half)] (max n1 n2) ⊤ (by simp)
      $$ Hsi Hr [Hns Hnd] Hlb with ⟨%hrc, Hr, Hcl⟩
  · unfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hns]; · iexact Hns
    iapply BigSepL.bigSepL_singleton.2
    iexact Hnd
  unfold osClaims
  icases BigSepL.bigSepL_cons.1 $$ Hcl with ⟨Hns, -⟩
  simp only [List.map_cons, List.map_nil] at hrc
  have hpair := Robust.crashLeaves_ren_pair (hmono (Nat.le_max_left _ _) hc1) (hmono (Nat.le_max_right _ _) hc2)
    hws hwd (GMap.lookup_delete _ _) hcd hrc
  imodintro
  iframe Hr
  iexists k
  isplitr; · ipureintro; exact ⟨hk, hpair⟩
  iexists _
  iframe Hns

end ren


/-! ## The arms -/

section arms
open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `RestDB`'s state has nothing pending and no rename. -/
theorem restDB_pr (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (L : GooseLocalGS GF) (d : DA) :
    ⊢ RestDB c img eqD r L d -∗ RestDB c img eqD r L d ∗ ⌜d.pend = none ∧ d.ren = none⌝ := by
  iintro H
  iunfold RestDB at H
  icases H with ⟨%hpr, H⟩
  isplitl
  · iunfold RestDB; iframe H; ipureintro; exact hpr
  · ipureintro; exact hpr

/-- **A saved image at rest is below the stored data or held** (I-S; `RestDB`'s snapshot directory): the saved
fragment of `k` names a file of the raw directory unless its removal fact holds (`bornRmD`: `k` at most the stored
index), and a file of the directory is a received image of `d` (the converse row). -/
theorem restDB_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (L : GooseLocalGS GF) (d : DA) (k : w64) :
    ⊢ RestDB c img eqD r L d -∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; snapSaved c.γsd k) -∗
      RestDB c img eqD r L d ∗
        ⌜(∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)) ∨ d.snaps !! uint.nat k ≠ none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  by_cases hk : ∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)
  · iintro H -
    iframe H
    ipureintro; exact .inl hk
  iintro H #Hs
  iunfold RestDB at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hx := snapCrash.snapDirRawM_saved R (config.snapDirOf c.dd) c.γsd (img L) (bornRmD d) M E k iprop(True)
    $$ [] [] Hs Hraw
  · iintro - Hrm
    iunfold bornRmD at Hrm
    icases Hrm with %hrm
    exact absurd hrm hk
  · ipureintro; trivial
  icases Hx with ⟨Hraw, -, %D', %hD', -⟩
  have hsn : d.snaps !! uint.nat k ≠ none := hf.2.2.2.2.2.2.2.2 k hD'.1 (by simp [hD'.2])
  isplitl
  · iunfold RestDB
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
    iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
    ipureintro; exact hf
  · ipureintro; exact .inr hsn

/-- **The `rest` arm crosses a crash** (D1; `dcur = d' = d`): `RestDB` at `L'` by `restDB_crash`, and K1's slice at
the frozen bound `C` with the new records `A2` (their certificates against the floor and the saved images). -/
theorem bornRest_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (d : DA) (R : Roots) (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelPB c.Conf c.confAt) C (dataAOfR c.confOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataHandB c img L γf g -∗ dataBodyB c eqD L γf g d .rest -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ⌜MOk (P := skelPB c.Conf c.confAt) C (dataAOfR c.confOf d) (A ++ A2) ∧
        Skel.Model.dataAbsCrash (skelPB c.Conf c.confAt) (dataAOfR c.confOf d) (dataAOfR c.confOf d)⌝ ∗
      RestDB c img eqD d.prov L' d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hh Hb #HSD Hin Hic
  ihave H := bornRest_join c img eqD L γf g d $$ [Hb]
  · iframe Hh Hb
  iunfold bornRestF at H
  icases H with ⟨HR, %D, %hdb, HK⟩
  icases restDB_pr c img eqD d.prov L d $$ HR with ⟨HR, %hpr⟩
  iunfold dsKBF at HK
  icases HK with ⟨-, Hfl⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  by_cases h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx D) ∨ ∃ D', d.snaps.lookup j = some D'
  · imod restDB_crash Q L L' V' c img eqD d.prov d R hfs hdf $$ Himg HR Hin Hic with HR
    imodintro
    iframe HR
    ipureintro
    exact ⟨MOk_bornRest c.confOf d hM hpr.1 hpr.2 hdb h2, dataAbsCrash_rest c.confOf hpr.1 hpr.2⟩
  obtain ⟨j, hj, hc⟩ : ∃ j, j ∈ A2 ∧ ¬(j ≤ uint.nat (metaIdx D) ∨ ∃ D', d.snaps.lookup j = some D') :=
    Classical.byContradiction fun hn => h2 fun j hj => Classical.byContradiction fun hc => hn ⟨j, hj, hc⟩
  obtain ⟨hjD, hjs⟩ := not_or.1 hc
  iexfalso
  ihave Hj := HSD $$ %j %hj
  ihave Hj := hSD j $$ Hj
  ihave Hc := SDK_floor c.γsd γf f j $$ Hj Ha
  icases Hc with ⟨-, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
  · ipureintro; omega
  · ihave Hs := restDB_saved c img eqD d.prov L d x $$ HR Hx
    icases Hs with ⟨-, %hs⟩
    ipureintro
    rcases hs with h | h
    · have := h D hdb; omega
    · subst hx
      obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.1 h
      exact hjs ⟨D', hD'⟩

/-- **`RestDB` at another provenance and the same directory** (the data's certificate moved to `r'`): the state's
fields `RestDB` reads (`pend`, `ren`, `db`, `snaps`) unchanged. -/
theorem restDB_reprov (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r r' : Option Nat) (L : GooseLocalGS GF) (d1 d2 : DA)
    (h : d2.pend = d1.pend ∧ d2.ren = d1.ren ∧ d2.db = d1.db ∧ d2.snaps = d1.snaps) :
    ⊢ RestDB c img eqD r L d1 -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(∀ D : backend.Data, ⌜d1.db = some D⌝ -∗ dbCertS c.γ r D -∗ dbCertS c.γ r' D)) -∗
      RestDB c img eqD r' L d2 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨ep, er, edb, esn⟩ := h
  have hRm : (bornRmD (GF := GF) d2) = bornRmD d1 := by
    funext k; unfold bornRmD; rw [edb]
  iintro H Hc
  iunfold RestDB at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hdc := Hc $$ %D %hf.2.2.2.2.2.1 Hdc
  iunfold RestDB
  rw [hRm]
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hf
  refine ⟨a1, a2, a3, a4, a5, edb ▸ a6, a7, ?_, ?_⟩
  · rw [esn]; exact a8
  · rw [esn]; exact a9

/-- `dataRunB`'s state has nothing pending and no rename, and its saved images are received ones (the converse row). -/
theorem dataRunB_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (r : Option Nat)
    (L : GooseLocalGS GF) (d : DA) (KB : backend.Data → backend.Data → IProp GF) (Rm : w64 → IProp GF) (U : IProp GF) :
    ⊢ dataRunB c img r L d KB Rm U -∗ dataRunB c img r L d KB Rm U ∗ ⌜d.pend = none ∧ d.ren = none⌝ ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(□ (∀ k : w64, snapSaved c.γsd k -∗ ⌜d.snaps !! uint.nat k ≠ none⌝))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold dataRunB at H
  icases H with ⟨%hpr, Hx, #H1, #H2, HU, #H3, Hid⟩
  isplitl [Hx HU Hid]
  · iunfold dataRunB
    iframe Hx H1 H2 HU H3 Hid
    ipureintro; exact hpr
  isplitr; · ipureintro; exact hpr
  iexact H2

/-- The `run` arm's strict payload law (persistent), read off the body. -/
theorem bodyRun_strict (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName)
    (g : DataGB) (d : DA) :
    ⊢ dataBodyB c eqD L γf g d .run -∗ dataBodyB c eqD L γf g d .run ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; dsKBStrict c (dsKBF c γf d.prov) d.prov) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [dataBodyB]
  iintro H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γrm, %γk, %γl, %γh, %hf, #HpR, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hpk, Htok, Htk, Hc1, Hc2, Hc3, #Hstr, HU, Hroot⟩, #Hsn, #Hcv, #Hfl⟩
  isplitl
  · iframe Hsn Hcv Hfl
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i0, hd, hm, hs, γt, γrm, γk, γl, γh
    iframe HpR H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hpk Htok Htk Hc1 Hc2 Hc3 Hstr HU Hroot
    ipureintro; exact hf
  · iexact Hstr

/-- **The `run` arm crosses a crash** (D10; `dcur = daCur d Dl Dn`, `d' = daRest d Dl D'`): the backend's commit
invariant leaves `D' ∈ {Dl, Dn}` and `RestDB` at `L'` (`runB_crash`), the payload's committed bound joined with the
slice's (`Clb_cmp`), the new records against the floor and the saved images. The pending data's certificate at no
provenance is the strict payload's (`dsKBStrict`, D1 (c) issue 6). -/
theorem bornRun_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (d : DA) (R : Roots) (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hM : MOk (P := skelPB c.Conf c.confAt) C (dataAOfR c.confOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataHandB c img L γf g -∗ dataBodyB c eqD L γf g d .run -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ MOk (P := skelPB c.Conf c.confAt) C' (dataAOfR c.confOf (daCur d Dl Dn)) (A ++ A2) ∧
          Skel.Model.dataAbsCrash (skelPB c.Conf c.confAt) (dataAOfR c.confOf (daCur d Dl Dn))
            (dataAOfR c.confOf (daRest d Dl D'))⌝ ∗
        RestDB c img eqD (daRest d Dl D').prov L' (daRest d Dl D') := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #Hc0 #Hcr #Hh Hb #HSD Hin Hic
  icases bodyRun_strict c eqD L γf g d $$ Hb with ⟨Hb, #Hstr⟩
  imod bornRun_revive c img eqD L γf g d $$ Hh Hb with HF
  iunfold bornRunF at HF
  icases HF with ⟨%Rm, %U, Hrun, #Hlb⟩
  icases dataRunB_saved c img d.prov L d (dsKBF c γf d.prov) Rm U $$ Hrun with ⟨Hrun, %hpr, #Hsv⟩
  obtain ⟨D0, hdb⟩ : ∃ D0, d.db = some D0 := by
    have := hM.2.2.1
    cases h : d.db with
    | none => simp [h] at this
    | some D0 => exact ⟨D0, rfl⟩
  imod runB_crash Q L L' V' c img eqD d.prov d R (dsKBF c γf d.prov) Rm U hfs hdf hQ $$ Himg Hdet Hcr Hrun Hin Hic
    with ⟨%Dl, %Dn, %D', %hD', HK, -, HR⟩
  iunfold dsKBStrict at Hstr
  icases Hstr $$ %Dl %Dn HK with ⟨HK, -, -, #Hcn⟩
  iunfold dsKBF at HK
  icases HK with ⟨HK, Hfl⟩
  iunfold dsKB at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, #HcN⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  ihave #Hl0 := Hlb $$ %D0 %hdb
  ihave %h0 := monoNatLbOwn_valid γf 1 f (uint.nat (metaIdx D0)) $$ Ha Hl0
  have hcmp : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C1 -∗ ⌜C <+: C1 ∨ C1 <+: C⌝ :=
    skelKR_Clb_cmp (GF := GF) (confAt := c.confAt) c.γ.cl c.confOf C C1
  ihave %hc := hcmp $$ Hc0 Hc1
  -- the new records
  by_cases h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx Dl) ∨ ∃ D'', d.snaps.lookup j = some D''
  rotate_left
  · obtain ⟨j, hj, hc'⟩ : ∃ j, j ∈ A2 ∧ ¬(j ≤ uint.nat (metaIdx Dl) ∨ ∃ D'', d.snaps.lookup j = some D'') :=
      Classical.byContradiction fun hn => h2 fun j hj => Classical.byContradiction fun hc => hn ⟨j, hj, hc⟩
    obtain ⟨hjD, hjs⟩ := not_or.1 hc'
    iexfalso
    ihave Hj := HSD $$ %j %hj
    ihave Hj := hSD j $$ Hj
    ihave Hc := SDK_floor c.γsd γf f j $$ Hj Ha
    icases Hc with ⟨-, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
    · ipureintro; omega
    · ihave %hs := Hsv $$ %x Hx
      ipureintro
      subst hx
      obtain ⟨D'', hD''⟩ := Option.ne_none_iff_exists'.1 hs
      exact hjs ⟨D'', hD''⟩
  -- the committed bound: the longer of the slice's and the payload's
  obtain ⟨C', hCe, hC', hIl, hIn⟩ : ∃ C', (C' = C1 ∨ C' = C) ∧ C <+: C' ∧
      Img (skelPB c.Conf c.confAt) C' (dataOfR c.confOf Dl) ∧ Img (skelPB c.Conf c.confAt) C' (dataOfR c.confOf Dn) := by
    rcases hc with h | h
    · exact ⟨C1, .inl rfl, h, hI.1, hI.2.1⟩
    · exact ⟨C, .inr rfl, List.prefix_refl C, Skel.Model.Img_prefix h hI.1, Skel.Model.Img_prefix h hI.2.1⟩
  have hmok := MOk_bornKeep c.confOf d hM hpr.2 hdb hC' hIl hIn (by omega) hI.2.2 h2
  have hac := dataAbsCrash_keep (confAt := c.confAt) c.confOf d hD'
  ihave #HC' : skelClb c.γ.cl C' $$ []
  · rcases hCe with rfl | rfl
    · iexact Hc1
    · iexact Hc0
  imodintro
  iexists Dl, Dn, D', C'
  iframe HC'
  isplitr; · ipureintro; exact ⟨hC', hmok, hac⟩
  by_cases hDl : D' = Dl
  · subst hDl
    iapply restDB_reprov c img eqD d.prov _ L' { d with db := some D' } _ ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2],
      by simp [daRest], by simp [daRest]⟩ $$ HR
    iintro %D %_ Hd
    have hp' : (daRest d D' D').prov = d.prov := by simp [daRest]
    rw [hp']
    iexact Hd
  · have hDn : D' = Dn := hD'.resolve_left hDl
    subst hDn
    iapply restDB_reprov c img eqD d.prov _ L' { d with db := some D' } _ ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2],
      by simp [daRest], by simp [daRest]⟩ $$ HR
    iintro %D %hD -
    have eD : D = D' := by simp at hD; exact hD.symm
    subst eD
    have hp' : (daRest d Dl D).prov = none := by simp [daRest, hDl]
    rw [hp']
    ihave #Hn := Hcn $$ %hDl
    iapply (dbCertS_gen G L L' c.γ none _) $$ Hn

end arms

end Skel
end etcd_dist
end EtcdGrove
end Perennial
