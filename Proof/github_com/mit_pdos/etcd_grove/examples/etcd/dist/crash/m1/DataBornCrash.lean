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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestWCrash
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
variable [GooseExts]

/-- **A record below the durable data's index is safe at the crash record** (I-S, `dbOK`'s first case): the stored
index only grows from the durable to the pending data. -/
theorem dbOK_daCur_of_le (d : DA) {Dl Dn : backend.Data} {j : Nat}
    (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)) (hj : j ≤ uint.nat (metaIdx Dl)) :
    Skel.Model.dbOK skelP (dataAOf (daCur d Dl Dn)) j := by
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
    Skel.Model.dbOK skelP (dataAOf (daCur d Dl Dn)) j :=
  .inr ⟨dataOf D, by simp [daCur, hj]⟩

/-- **`MOk` at the crash record of an open backend** (D10's reassembly, `MOk_of_backendHalf`; the `ropen` and `run`
arms, and `rest` at `Dl = Dn = D0`): from the frozen state's slice at `C` (no pending data, no rename, `db = D0`), a
longer committed bound `C'` of which both data are images, the stored index not decreasing from `D0` through `Dl` to
`Dn`, and each new record `j ∈ A2` below `Dl`'s index or a received image. -/
theorem MOk_bornKeep (d : DA) {C C' : List LogEntry} {A A2 : List Nat} {D0 Dl Dn : backend.Data}
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hren : d.ren = none) (hdb : d.db = some D0) (hCC : C <+: C')
    (hl : Img skelP C' (dataOf Dl)) (hn : Img skelP C' (dataOf Dn))
    (h0l : uint.nat (metaIdx D0) ≤ uint.nat (metaIdx Dl)) (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn))
    (h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx Dl) ∨ ∃ D, d.snaps.lookup j = some D) :
    MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2) := by
  obtain ⟨⟨-, hBs⟩, hc, -, hS, -⟩ := hM
  refine MOk_of_backendHalf d C' (A ++ A2) hl hn (fun j D h => ?_) (fun j hj => ?_) (fun k hk => ?_)
  · have h' : (dataAOf d).snaps j = some D := by simpa [daCur] using h
    exact ⟨Skel.Model.Img_prefix hCC (hBs j D h'), hc j D h'⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · rcases hS j hA with hall | ⟨D, hD⟩
      · have := hall (dataOf D0) (.inl (by simp [hdb]))
        exact dbOK_daCur_of_le d hln (by simp only [dataOf] at this; omega)
      · exact .inr ⟨D, by simpa [daCur] using hD⟩
    · rcases h2 j hA2 with h | ⟨D, hD⟩
      · exact dbOK_daCur_of_le d hln h
      · exact dbOK_daCur_of_snap d Dl Dn hD
  · simp [daCur, hren] at hk

/-- `daCur` at one data that is already `db` with nothing pending is the state itself. -/
theorem daCur_self {d : DA} {D : backend.Data} (hdb : d.db = some D) (hp : d.pend = none) : daCur d D D = d := by
  rw [daCur_same]; cases d; simp_all

/-- **`MOk` during the rename of `j`** (the `ren j` arm; `dcur = d`): the frozen slice at a longer bound, with each new
record `j' ∈ A2` below the durable data's index or a received image, and at most the rename's index or received
(`MOk`'s rename clause). -/
theorem MOk_bornRen (d : DA) {C C' : List LogEntry} {A A2 : List Nat} {Dn : backend.Data} {j : Nat}
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hp : d.pend = none) (hren : d.ren = some j) (hdb : d.db = some Dn) (hCC : C <+: C')
    (h2 : ∀ j' ∈ A2, (j' ≤ uint.nat (metaIdx Dn) ∨ ∃ D, d.snaps.lookup j' = some D) ∧
      (j' ≤ j ∨ ∃ D, d.snaps.lookup j' = some D)) :
    MOk (P := skelP) C' (dataAOf d) (A ++ A2) := by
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
      · exact .inr ⟨dataOf D, by simp [hD]⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · exact (hR k hk).2 j' hA
    · have hk' : k = j := by simp [hren] at hk; exact hk.symm
      subst hk'
      rcases (h2 j' hA2).2 with h | ⟨D, hD⟩
      · exact .inl h
      · exact .inr ⟨dataOf D, by simp [hD]⟩

/-- **A crash at rest is K1's first case** (no pending data, no rename): `d` itself. -/
theorem dataAbsCrash_rest {d : DA} (hp : d.pend = none) (hr : d.ren = none) :
    Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d) := by
  left; simp [dataAOf, hp, hr]

/-- **A crash that loses the rename is K1's first case**: `d` without the rename. -/
theorem dataAbsCrash_renLost {d : DA} (hp : d.pend = none) :
    Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf { d with ren := none }) := by
  left; simp [dataAOf, hp]

/-- **`MOk` at rest** (the `rest` arm; `dcur = d`): the frozen slice, with each new record `j ∈ A2` below the stored
data's index or a received image. -/
theorem MOk_bornRest (d : DA) {C : List LogEntry} {A A2 : List Nat} {D0 : backend.Data}
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hp : d.pend = none) (hren : d.ren = none) (hdb : d.db = some D0)
    (h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx D0) ∨ ∃ D, d.snaps.lookup j = some D) :
    MOk (P := skelP) C (dataAOf d) (A ++ A2) := by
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
    · exact .inr ⟨dataOf D, by simp [hD]⟩

/-- **`MOk` at rest without a backend** (the `rest` arm at `d.db = none`, ledger 42423a0f48c): every new record is
safe (no data to be below). -/
theorem MOk_bornRestNone (d : DA) {C : List LogEntry} {A A2 : List Nat}
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hp : d.pend = none) (hren : d.ren = none) (hdb : d.db = none) :
    MOk (P := skelP) C (dataAOf d) (A ++ A2) := by
  obtain ⟨hB, hc, hne, hS, hR⟩ := hM
  refine ⟨hB, hc, hne, fun j' hj => ?_, fun k hk => by simp [hren] at hk⟩
  rcases List.mem_append.1 hj with hA | hA2
  · exact hS j' hA
  · left
    intro D hD
    rcases hD with h' | h'
    · simp [hdb] at h'
    · simp [hp] at h'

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

/-- `RestDBR`'s state has nothing pending and no rename. -/
theorem restDB_pr (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    ⊢ RestDBR c img eqD r Rm L d -∗ RestDBR c img eqD r Rm L d ∗ ⌜d.pend = none ∧ d.ren = none⌝ := by
  iintro H
  iunfold RestDBR at H
  icases H with ⟨%hpr, H⟩
  isplitl
  · iunfold RestDBR; iframe H; ipureintro; exact hpr
  · ipureintro; exact hpr

/-- **A saved image at rest is below the stored data or held** (I-S; `RestDBR`'s snapshot directory): the saved
fragment of `k` names a file of the raw directory unless its removal fact holds (`hRm`: the removal row's floor, `k` at
most the stored index; `rmLiveB_floor`), and a file of the directory is a received image of `d` (the converse row). -/
theorem restDB_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA)
    (k : w64) (hRm : Rm k ⊢ ⌜∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)⌝) :
    ⊢ RestDBR c img eqD r Rm L d -∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; snapSaved c.γsd k) -∗
      RestDBR c img eqD r Rm L d ∗
        ⌜(∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)) ∨ d.snaps !! uint.nat k ≠ none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  by_cases hk : ∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)
  · iintro H -
    iframe H
    ipureintro; exact .inl hk
  iintro H #Hs
  iunfold RestDBR at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hx := snapCrash.snapDirRawM_saved R (config.snapDirOf c.dd) c.γsd (img L) Rm M E k iprop(True)
    $$ [] [] Hs Hraw
  · iintro - Hrm
    ihave %hrm := hRm $$ Hrm
    exact absurd hrm hk
  · ipureintro; trivial
  icases Hx with ⟨Hraw, -, %D', %hD', -⟩
  have hEM : E !! k ≠ none ∧ M !! k ≠ none := ⟨hD'.1, by simp [hD'.2]⟩
  icases Hconv $$ %k %hEM with (%hsn | Hrm)
  rotate_left
  · ihave %hrm := hRm $$ Hrm
    exact absurd hrm hk
  isplitl
  · iunfold RestDBR
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
    iframe Hconv H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
    ipureintro; exact hf
  · ipureintro; exact .inr hsn

/-- `RestDBwP`'s state has nothing pending and no rename. -/
theorem restDBwP_pr (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    ⊢ RestDBwP c img eqD o W Rm L d -∗ RestDBwP c img eqD o W Rm L d ∗ ⌜d.pend = none ∧ d.ren = none⌝ := by
  iintro H
  iunfold RestDBwP at H
  icases H with ⟨%hpr, H⟩
  isplitl
  · iunfold RestDBwP; iframe H; ipureintro; exact hpr
  · ipureintro; exact hpr

/-- **A saved image is below the held data or held** (`restDB_saved` at `RestDBwP`): an index above the held data
needs the snapshot directory (the data holds a backend), whose raw directory names the saved fragment's file unless
its removal fact holds. -/
theorem restDBwP_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA)
    (k : w64) (hRm : Rm k ⊢ ⌜∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)⌝) :
    ⊢ RestDBwP c img eqD o W Rm L d -∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; snapSaved c.γsd k) -∗
      RestDBwP c img eqD o W Rm L d ∗
        ⌜(∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)) ∨ d.snaps !! uint.nat k ≠ none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  by_cases hk : ∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)
  · iintro H -
    iframe H
    ipureintro; exact .inl hk
  have hdb : d.db ≠ none := fun h => hk (fun D hD => by simp [h] at hD)
  iintro H #Hs
  iunfold RestDBwP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, #Hconv, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  rcases os with _ | s
  · exact absurd rfl (hf.2.2.1 (.inl hdb))
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, %hss, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  ihave Hx := snapCrash.snapDirRawM_saved R (config.snapDirOf c.dd) c.γsd (img L) Rm M E k iprop(True)
    $$ [] [] Hs Hraw
  · iintro - Hrm
    ihave %hrm := hRm $$ Hrm
    exact absurd hrm hk
  · ipureintro; trivial
  icases Hx with ⟨Hraw, -, %D', %hD', -⟩
  have hEM : E !! k ≠ none ∧ M !! k ≠ none := ⟨hD'.1, by simp [hD'.2]⟩
  icases Hconv $$ %k %hEM with (%hsn | Hrm)
  rotate_left
  · ihave %hrm := hRm $$ Hrm
    exact absurd hrm hk
  isplitl
  · iunfold RestDBwP
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E
    iframe Hconv Hl0 Hl1 Hroot
    isplitr; · ipureintro; exact hf
    isimp only [orow_some]
    iexists u, nl
    iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
    ipureintro; exact hss
  · ipureintro; exact .inr hsn

/-- (I-S, D64) **Extract `uint.nat k ≤ f` into `RestDBwP`'s `rmLiveB` removal row and converse snaps row** without
consuming `monoNatAuthOwn γf 1 f`. -/
theorem restDBwP_rm_monoNat (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop)
    (γf : GName) (WLb : Nat → IProp GF) (f : Nat) (L : GooseLocalGS GF) (d : DA) :
    ⊢ monoNatAuthOwn (GF := GF) γf 1 f -∗ RestDBwP c img eqD o W (rmLiveB γf WLb) L d -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗ RestDBwP c img eqD o W (rmLiveF WLb f) L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hauth H
  iunfold RestDBwP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, #Hconv, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  icases converse_rm_monoNat (γf := γf) (f := f) (Rm := rmLiveB γf WLb) (E := E) (M := M)
      (P := fun k => d.snaps !! uint.nat k ≠ none) $$ [] Hauth Hconv with ⟨Hauth, #HconvF⟩
  · iintro !> %k Hrm; iapply rmLiveB_lb γf WLb k $$ Hrm
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    iframe Hauth
    iunfold RestDBwP
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, none, M, E
    isimp only [orow_none]
    iframe Hl0 Hl1 Hos Hroot
    isplitr; · ipureintro; simpa using hf
    iintro !> %k %hEM
    icases HconvF $$ %k %hEM with (%hs | ⟨Hrm, %hle⟩)
    · ileft; ipureintro; exact hs
    · iright; iapply rmLiveB_to_liveF γf WLb f k; iframe Hrm; ipureintro; exact hle
  · isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hss, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    icases snapCrash.snapDirRawM_rm_monoNat R (config.snapDirOf c.dd) c.γsd γf f (img L) (rmLiveB γf WLb) M E
        $$ [] Hauth Hraw with ⟨Hauth, Hraw⟩
    · iintro !> %k Hrm; iapply rmLiveB_lb γf WLb k $$ Hrm
    ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L)
      (fun k => iprop(rmLiveB γf WLb k ∗ ⌜uint.nat k ≤ f⌝)) (rmLiveF WLb f) M E $$ [] Hraw
    · iintro !> %k ⟨Hrm, %hle⟩; iapply rmLiveB_to_liveF γf WLb f k; iframe Hrm; ipureintro; exact hle
    iframe Hauth
    iunfold RestDBwP
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E
    iframe Hl0 Hl1 Hroot
    isplitr; · ipureintro; exact hf
    isplitr
    · iintro !> %k %hEM
      icases HconvF $$ %k %hEM with (%hs | ⟨Hrm, %hle⟩)
      · ileft; ipureintro; exact hs
      · iright; iapply rmLiveB_to_liveF γf WLb f k; iframe Hrm; ipureintro; exact hle
    isimp only [orow_some]
    iexists u, nl
    iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
    ipureintro; exact hss

/-- **The `rest` arm crosses a crash** (D1; `dcur = d' = d`; ledger 42423a0f48c): `RestDBw` beside the crashed WAL `w'`
at `L'` by `restDBwP_crash`: the image row's guard, the data's bit open (`n = 0`), becomes `noRecord w'` by the bit's
authority and the WAL's half `□ (⌜¬ noRecord w'⌝ → bootClosed g.γb)` (`bootBit_noRecord`), the removal row's live
form the law beside `w'` by the store's conversion `HL`; and K1's slice at the frozen bound `C` with the new records
`A2` (their certificates against the floor and the saved images; every record safe when `d` holds no backend). -/
theorem bornRest_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (v : Option (Ino × NamesH × NamesH))
    (w w' : Robust.WalAbs) (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w'))
    (d : DA) (R : Roots)
    (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      dataHandB c img L γf WLb g -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; monoNatAuthOwn g.γb (1 : Qp).half n) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ bootOpened g.γb)) -∗
      dataBodyB c eqD L γf g WLb n d (.rest v) -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ⌜MOk (P := skelP) C (dataAOf d) (A ++ A2) ∧
        Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d)⌝ ∗
      RestDBw c img eqD w' L' d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hwlw #Hh Hbit #Hgd #Hop Hb #HSD Hin Hic
  -- (Data/K1 step 4) past the boot rest: no removal window
  icases bootOpened_pos g.γb _ n $$ [Hbit] with ⟨Hbit, %hpos⟩
  · iframe Hbit Hop
  ihave %hn := bootBit_noRecord g.γb _ n w' $$ [Hbit]
  · iframe Hbit Hgd
  iunfold RestDBw
  ihave H := bornRest_join c img eqD L γf g WLb n v d $$ [Hb]
  · iframe Hh Hb
  iunfold bornRestF at H
  icases H with ⟨HR, HK⟩
  icases restDBwP_pr c img eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L d $$ HR with ⟨HR, %hpr⟩
  ihave #Hid : □ (∀ k, rmLawW (GF := GF) w' d k -∗ rmLawW w' d k) $$ []
  · iintro !> %k H; iexact H
  cases hdb : d.db with
  | none =>
    ihave #HL : □ (∀ k, rmLiveB γf WLb k -∗ rmLawW w' d k) $$ []
    · iapply (rmLawW_of_live_none γf WLb hcG d hdb) $$ Hwlw
    imod restDBwP_crash Q L L' V' c img eqD hn (bornWin v n) noWin (v ≠ none ∧ n = 0)
      (fun _ _ h hu => bornWin_open h hu) (fun _ => rfl) (rmLiveB γf WLb) (rmLawW w' d) (rmLawW w' d) d R hfs
      hdf $$ Himg HL Hid HR Hin Hic with HR
    icases HR with (HR | ⟨%hW, -⟩)
    rotate_left
    · exact absurd hW.1.2 (by omega)
    imodintro
    iframe HR
    ipureintro
    exact ⟨MOk_bornRestNone d hM hpr.1 hpr.2 hdb, dataAbsCrash_rest hpr.1 hpr.2⟩
  | some D =>
    isimp only [orow_some] at HK
    iunfold dsKBF at HK
    icases HK with ⟨-, Hfl⟩
    iunfold bornFloor at Hfl
    icases Hfl with ⟨%f, Ha, %hf⟩
    icases restDBwP_rm_monoNat c img eqD (n < 3) (bornWin v n) γf WLb f L d $$ Ha HR with ⟨Ha, HR⟩
    ihave #HL : □ (∀ k, rmLiveF WLb f k -∗ rmLawW w' d k) $$ []
    · iapply (rmLawW_of_liveF WLb hcG f d (fun D0 hD0 => by rw [hdb] at hD0; cases hD0; exact hf.1)) $$ Hwlw
    by_cases h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx D) ∨ ∃ D', d.snaps.lookup j = some D'
    · imod restDBwP_crash Q L L' V' c img eqD hn (bornWin v n) noWin (v ≠ none ∧ n = 0)
        (fun _ _ h hu => bornWin_open h hu) (fun _ => rfl) (rmLiveF WLb f) (rmLawW w' d) (rmLawW w' d) d R hfs
        hdf $$ Himg HL Hid HR Hin Hic with HR
      icases HR with (HR | ⟨%hW, -⟩)
      rotate_left
      · exact absurd hW.1.2 (by omega)
      imodintro
      iframe HR
      ipureintro
      exact ⟨MOk_bornRest d hM hpr.1 hpr.2 hdb h2, dataAbsCrash_rest hpr.1 hpr.2⟩
    obtain ⟨j, hj, hc⟩ : ∃ j, j ∈ A2 ∧ ¬(j ≤ uint.nat (metaIdx D) ∨ ∃ D', d.snaps.lookup j = some D') :=
      Classical.byContradiction fun hn => h2 fun j hj => Classical.byContradiction fun hc => hn ⟨j, hj, hc⟩
    obtain ⟨hjD, hjs⟩ := not_or.1 hc
    iexfalso
    ihave Hj := HSD $$ %j %hj
    ihave Hj := hSD j $$ Hj
    ihave Hc := SDK_floor c.γsd γf f j $$ Hj Ha
    icases Hc with ⟨Ha, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
    · ipureintro; omega
    · ihave Hs := restDBwP_saved c img eqD (n < 3) (bornWin v n) (rmLiveF WLb f) L d x
        (by iintro Hrm; iunfold rmLiveF at Hrm; icases Hrm with ⟨-, -, %hle⟩; ipureintro; intro D0 hD0; rw [hdb] at hD0; cases hD0; omega)
        $$ HR Hx
      icases Hs with ⟨-, %hs⟩
      ipureintro
      rcases hs with h | h
      · have := h D hdb; omega
      · subst hx
        obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.1 h
        exact hjs ⟨D', hD'⟩

/-- **`RestDBR` at another provenance, another removal row and the same directory** (the data's certificate moved to
`r'`, the removal row along `Hrm`): the state's fields `RestDBR` reads (`pend`, `ren`, `db`, `snaps`) unchanged. -/
theorem restDB_reprov (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r r' : Option Nat) (Rm1 Rm2 : w64 → IProp GF) (L : GooseLocalGS GF)
    (d1 d2 : DA) (h : d2.pend = d1.pend ∧ d2.ren = d1.ren ∧ d2.db = d1.db ∧ d2.snaps = d1.snaps) :
    ⊢ RestDBR c img eqD r Rm1 L d1 -∗ □ (∀ k, Rm1 k -∗ Rm2 k) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(∀ D : backend.Data, ⌜d1.db = some D⌝ -∗ dbCertS c.γ r D -∗ dbCertS c.γ r' D)) -∗
      RestDBR c img eqD r' Rm2 L d2 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨ep, er, edb, esn⟩ := h
  iintro H #Hrm Hc
  iunfold RestDBR at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hdc := Hc $$ %D %hf.2.2.2.2.2.1 Hdc
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) Rm1 Rm2 M E $$ Hrm Hraw
  iunfold RestDBR
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  isplitr
  · ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hf
    refine ⟨a1, a2, a3, a4, a5, edb ▸ a6, a7, ?_⟩
    rw [esn]; exact a8
  · iintro !> %k %hEM
    icases Hconv $$ %k %hEM with (%hs | Hrk)
    · ileft; ipureintro; rw [esn]; exact hs
    · iright; iapply Hrm $$ %k Hrk

/-- (Data/K1 P2) `restDB_reprov` at the guard `o` (`RestDBRP`). -/
theorem restDBRP_reprov (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r r' : Option Nat) (Rm1 Rm2 : w64 → IProp GF)
    (L : GooseLocalGS GF) (d1 d2 : DA) (h : d2.pend = d1.pend ∧ d2.ren = d1.ren ∧ d2.db = d1.db ∧ d2.snaps = d1.snaps) :
    ⊢ RestDBRP c img eqD o r Rm1 L d1 -∗ □ (∀ k, Rm1 k -∗ Rm2 k) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(∀ D : backend.Data, ⌜d1.db = some D⌝ -∗ dbCertP c.γ o r D -∗ dbCertP c.γ o r' D)) -∗
      RestDBRP c img eqD o r' Rm2 L d2 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨ep, er, edb, esn⟩ := h
  iintro H #Hrm Hc
  iunfold RestDBRP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hdc := Hc $$ %D %hf.2.2.2.2.2.1 Hdc
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) Rm1 Rm2 M E $$ Hrm Hraw
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  isplitr
  · ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hf
    refine ⟨a1, a2, a3, a4, a5, edb ▸ a6, a7, ?_⟩
    rw [esn]; exact a8
  · iintro !> %k %hEM
    icases Hconv $$ %k %hEM with (%hs | Hrk)
    · ileft; ipureintro; rw [esn]; exact hs
    · iright; iapply Hrm $$ %k Hrk

/-- (I-S, D64) **Extract `uint.nat k ≤ f` into `RestDBR`'s removal row and converse snaps row** without consuming
`monoNatAuthOwn γf 1 f`. -/
theorem restDBR_rm_monoNat (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF)
    (γf : GName) (f : Nat) (L : GooseLocalGS GF) (d : DA) :
    ⊢ □ (∀ k, Rm k -∗ monoNatLbOwn (GF := GF) γf (uint.nat k)) -∗
      monoNatAuthOwn (GF := GF) γf 1 f -∗ RestDBR c img eqD r Rm L d -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗ RestDBR c img eqD r (fun k => iprop(Rm k ∗ ⌜uint.nat k ≤ f⌝)) L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HrmF Hauth H
  iunfold RestDBR at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  icases converse_rm_monoNat (γf := γf) (f := f) (Rm := Rm) (E := E) (M := M)
      (P := fun k => d.snaps !! uint.nat k ≠ none) $$ HrmF Hauth Hconv with ⟨Hauth, #HconvF⟩
  icases snapCrash.snapDirRawM_rm_monoNat R (config.snapDirOf c.dd) c.γsd γf f (img L) Rm M E
      $$ HrmF Hauth Hraw with ⟨Hauth, Hraw⟩
  iframe Hauth
  iunfold RestDBR
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe HconvF H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro; exact hf

/-- (I-S, D64) **Extract `uint.nat k ≤ f` into `RestDBRP`'s removal row and converse snaps row** without consuming
`monoNatAuthOwn γf 1 f`. -/
theorem restDBRP_rm_monoNat (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat) (Rm : w64 → IProp GF)
    (γf : GName) (f : Nat) (L : GooseLocalGS GF) (d : DA) :
    ⊢ □ (∀ k, Rm k -∗ monoNatLbOwn (GF := GF) γf (uint.nat k)) -∗
      monoNatAuthOwn (GF := GF) γf 1 f -∗ RestDBRP c img eqD o r Rm L d -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗ RestDBRP c img eqD o r (fun k => iprop(Rm k ∗ ⌜uint.nat k ≤ f⌝)) L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HrmF Hauth H
  iunfold RestDBRP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  icases converse_rm_monoNat (γf := γf) (f := f) (Rm := Rm) (E := E) (M := M)
      (P := fun k => d.snaps !! uint.nat k ≠ none) $$ HrmF Hauth Hconv with ⟨Hauth, #HconvF⟩
  icases snapCrash.snapDirRawM_rm_monoNat R (config.snapDirOf c.dd) c.γsd γf f (img L) Rm M E
      $$ HrmF Hauth Hraw with ⟨Hauth, Hraw⟩
  iframe Hauth
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe HconvF H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro; exact hf

/-- `dataRunB`'s state has nothing pending and no rename, and its saved images are received or removed (the converse row). -/
theorem dataRunB_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (o : Prop) (r : Option Nat)
    (L : GooseLocalGS GF) (d : DA) (KB : backend.Data → backend.Data → IProp GF) (Rm : w64 → IProp GF) (U : IProp GF) :
    ⊢ dataRunB c img o r L d KB Rm U -∗ dataRunB c img o r L d KB Rm U ∗ ⌜d.pend = none ∧ d.ren = none⌝ ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(□ (∀ k : w64, snapSaved c.γsd k -∗ ⌜d.snaps !! uint.nat k ≠ none⌝ ∨ Rm k))) := by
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

/-- The floor's authority bounds the held data's stored index (from the body's persistent lower bound). -/
theorem floor_lb_all (γf : GName) (f : Nat) (d : DA) :
    ⊢ monoNatAuthOwn (GF := GF) γf 1 f -∗
      □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) -∗
      ⌜∀ D0, d.db = some D0 → uint.nat (metaIdx D0) ≤ f⌝ := by
  iintro Ha #Hlb
  cases hdb : d.db with
  | none => ipureintro; intro D0 h; cases h
  | some D0 =>
    ihave #Hl0 := Hlb $$ %D0 %rfl
    ihave %h0 := monoNatLbOwn_valid γf 1 f (uint.nat (metaIdx D0)) $$ Ha Hl0
    ipureintro; intro D1 h; cases h; exact h0.2

/-- **The `run` arm crosses a crash** (D10; `dcur = daCur d Dl Dn`, `d' = daRest d Dl D'`): the backend's commit
invariant leaves `D' ∈ {Dl, Dn}` and `RestDB` beside the crashed WAL `w'` at `L'` (`runB_crash` + `restDBRP_rm_monoNat`
at `dsKBF`'s floor `f`), the payload's committed bound joined with the slice's (`Clb_cmp`), the new records against
the floor and the saved images. (Data/K1 P2) The payload's rows at the actual pair are at the WAL's guard
(`kbStageB_crash`: the commit owner's stage share and the WAL's half `□ (⌜¬ noRecord w'⌝ → bootClosed g.γb)`), so the
post is `RestDBRP` at `noRecord w'`; the pending data's row at no provenance is the payload's (D1 (c) issue 6). -/
theorem bornRun_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) {o : Nat} (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d .run -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (MOk (P := skelP) C (dataAOf d) A → MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2)) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf (daCur d Dl Dn))
            (dataAOf (daRest d Dl D')) ∧ (D' = Dl ∨ D' = Dn)⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn g.γb 2)) ∗
        RestDBRP c img eqD (noRecord w') (daRest d Dl D').prov (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #Hwlw #Hc0 #Hcr #Hgd #Hh Hb #HSD Hin Hic
  imod bornRun_revive c img eqD L γf g WLb o d w' $$ Hgd Hh Hb with HF
  iunfold bornRunF at HF
  icases HF with ⟨%γrm, %U, Hrun, #Hlb⟩
  icases dataRunB_saved c img (noRecord w') d.prov L d (kbStageB c γf g.γb d.prov) (rmRunB γf γrm WLb) U $$ Hrun
    with ⟨Hrun, %hpr, #Hsv⟩
  imod runB_crash Q L L' V' c img eqD (noRecord w') d.prov d R (kbStageB c γf g.γb d.prov) (rmRunB γf γrm WLb) U
    hfs hdf hQ $$ Himg Hdet Hcr Hrun Hin Hic
    with ⟨%Dl, %Dn, %D', %hD', HK, -, HR⟩
  icases kbStageB_pre c γf g.γb d.prov Dl Dn $$ HK with ⟨HK, #Hpre⟩
  icases kbStageB_crash c γf g.γb d.prov Dl Dn w' $$ HK Hgd with ⟨HK, Hfl⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, #HcN, #Hcn⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  ihave %h0all := floor_lb_all γf f d $$ Ha Hlb
  have hcmp : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C1 -∗ ⌜C <+: C1 ∨ C1 <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C1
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
    icases Hc with ⟨Ha, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
    · ipureintro; omega
    · icases Hsv $$ %x Hx with (%hs | Hrm)
      · ipureintro
        subst hx
        obtain ⟨D'', hD''⟩ := Option.ne_none_iff_exists'.1 hs
        exact hjs ⟨D'', hD''⟩
      · ihave %hle := rmLiveB_floor γf WLb f x $$ Ha [Hrm]
        · iapply rmRunB_to_live γf γrm WLb x $$ Hrm
        ipureintro; omega
  -- the committed bound: the longer of the slice's and the payload's
  obtain ⟨C', hCe, hC', hIl, hIn⟩ : ∃ C', (C' = C1 ∨ C' = C) ∧ C <+: C' ∧
      Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn) := by
    rcases hc with h | h
    · exact ⟨C1, .inl rfl, h, hI.1, hI.2.1⟩
    · exact ⟨C, .inr rfl, List.prefix_refl C, Skel.Model.Img_prefix h hI.1, Skel.Model.Img_prefix h hI.2.1⟩
  have hmok : MOk (P := skelP) C (dataAOf d) A → MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2) := by
    intro hM
    obtain ⟨D0, hdb⟩ : ∃ D0, d.db = some D0 := by
      have := hM.2.2.1
      cases h : d.db with
      | none => simp [h] at this
      | some D0 => exact ⟨D0, rfl⟩
    have h0 := h0all D0 hdb
    exact MOk_bornKeep d hM hpr.2 hdb hC' hIl hIn (by omega) hI.2.2 h2
  have hac := dataAbsCrash_keep d hD'
  have hfD' : f ≤ uint.nat (metaIdx D') := by rcases hD' with rfl | rfl <;> omega
  icases restDBRP_rm_monoNat c img eqD (noRecord w') d.prov (rmRunB γf γrm WLb) γf f L' { d with db := some D' }
      $$ [] Ha HR with ⟨Ha, HR⟩
  · iintro !> %k Hrm
    iapply rmLiveB_lb γf WLb k
    iapply rmRunB_to_live γf γrm WLb k $$ Hrm
  ihave #HL : □ (∀ k, (rmRunB γf γrm WLb k ∗ ⌜uint.nat k ≤ f⌝) -∗ rmLawW w' (daRest d Dl D') k) $$ []
  · iintro !> %k ⟨Hrm, %hle⟩
    iapply (rmLawW_of_liveF WLb hcG f (daRest d Dl D') (fun D1 hD1 => by simp [daRest] at hD1; subst hD1; exact hfD'))
      $$ Hwlw %k
    iapply rmLiveB_to_liveF γf WLb f k
    isplitl [Hrm]; · iapply rmRunB_to_live γf γrm WLb k $$ Hrm
    ipureintro; exact hle
  ihave #HC' : skelClb c.γ.cl C' $$ []
  · rcases hCe with rfl | rfl
    · iexact Hc1
    · iexact Hc0
  imodintro
  iexists Dl, Dn, D', C'
  iframe HC' Hpre
  isplitr; · ipureintro; exact ⟨hC', hmok, hac, hD'⟩
  by_cases hDl : D' = Dl
  · subst hDl
    iapply restDBRP_reprov c img eqD (noRecord w') d.prov _ _ _ L' { d with db := some D' } _
      ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2], by simp [daRest], by simp [daRest]⟩ $$ HR HL
    iintro %D %_ Hd
    have hp' : (daRest d D' D').prov = d.prov := by simp [daRest]
    rw [hp']
    iexact Hd
  · have hDn : D' = Dn := hD'.resolve_left hDl
    subst hDn
    iapply restDBRP_reprov c img eqD (noRecord w') d.prov _ _ _ L' { d with db := some D' } _
      ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2], by simp [daRest], by simp [daRest]⟩ $$ HR HL
    iintro %D %hD -
    have eD : D = D' := by simp at hD; exact hD.symm
    subst eD
    have hp' : (daRest d Dl D).prov = none := by simp [daRest, hDl]
    rw [hp']
    ihave #Hn := Hcn $$ %hDl
    iapply (dbCertP_gen G L L' c.γ (noRecord w') none _) $$ Hn


/-! ## `RestDB` with its `db` file's resource generic (the `ropen` arm) -/

/-- **`RestDB`'s rows with the `db` file's resource `X i` and the removal facts `Rm` generic** (for the `ropen` arm,
whose file is lent to the open's record): `RestDBR … Rm` is the instance `X i := fileHoldsMDurCI i D ∗ dbCertS r D` at
`d.db = some D` (`restDB_ofX`). -/
def RestDBX (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d : DA) (Rm : w64 → IProp GF)
    (X : Ino → IProp GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i : Ino) (hd hm hs : NamesH) (M : GMap w64 backend.Data) (E : GMap w64 Unit),
      ⌜(c.dd, jd) ∈ R ∧ namesSettled jd hd ∧ namesSettled jm hm ∧ namesSettled js hs ∧ dataLeftNamesU jd jm hd hm ∧
        hs.cur !! go!"db" = some (.file i) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D')⌝ ∗
      □ (∀ k : w64, ⌜E !! k ≠ none ∧ M !! k ≠ none⌝ -∗ ⌜d.snaps !! uint.nat k ≠ none⌝ ∨ Rm k) ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ X i ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) Rm M E ∗
      dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- `RestDBX` along maps of its removal facts and its file's resource, at a state with the same `pend`, `ren`, `snaps`
(it reads nothing else of the state). -/
theorem restDBX_mono (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d1 d2 : DA) (Rm1 Rm2 : w64 → IProp GF)
    (X1 X2 : Ino → IProp GF) (h : d2.pend = d1.pend ∧ d2.ren = d1.ren ∧ d2.snaps = d1.snaps) :
    ⊢ RestDBX c img eqD L d1 Rm1 X1 -∗ □ (∀ k, Rm1 k -∗ Rm2 k) -∗ (∀ i, X1 i -∗ X2 i) -∗
      RestDBX c img eqD L d2 Rm2 X2 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨ep, er, esn⟩ := h
  iintro H #Hrm Hx
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hraw, Hroot⟩, Hid⟩
  ihave Hf := Hx $$ %i Hf
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) Rm1 Rm2 M E $$ Hrm Hraw
  iunfold RestDBX
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hraw Hroot
  isplitr
  · ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hf
    refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
    rw [esn]; exact a7
  · iintro !> %k %hEM
    icases Hconv $$ %k %hEM with (%hs | Hrk)
    · ileft; ipureintro; rw [esn]; exact hs
    · iright; iapply Hrm $$ %k Hrk

/-- (I-S, D64) **Extract `uint.nat k ≤ f` into `RestDBX`'s `rmLiveB` removal row and converse snaps row** without
consuming `monoNatAuthOwn γf 1 f`. -/
theorem restDBX_rm_monoNat (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d : DA)
    (γf : GName) (WLb : Nat → IProp GF) (f : Nat) (X : Ino → IProp GF) :
    ⊢ monoNatAuthOwn (GF := GF) γf 1 f -∗ RestDBX c img eqD L d (rmLiveB γf WLb) X -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗ RestDBX c img eqD L d (rmLiveF WLb f) X := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hauth H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hraw, Hroot⟩, Hid⟩
  icases converse_rm_monoNat (γf := γf) (f := f) (Rm := rmLiveB γf WLb) (E := E) (M := M)
      (P := fun k => d.snaps !! uint.nat k ≠ none) $$ [] Hauth Hconv with ⟨Hauth, #HconvF⟩
  · iintro !> %k Hrm; iapply rmLiveB_lb γf WLb k $$ Hrm
  icases snapCrash.snapDirRawM_rm_monoNat R (config.snapDirOf c.dd) c.γsd γf f (img L) (rmLiveB γf WLb) M E
      $$ [] Hauth Hraw with ⟨Hauth, Hraw⟩
  · iintro !> %k Hrm; iapply rmLiveB_lb γf WLb k $$ Hrm
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L)
    (fun k => iprop(rmLiveB γf WLb k ∗ ⌜uint.nat k ≤ f⌝)) (rmLiveF WLb f) M E $$ [] Hraw
  · iintro !> %k ⟨Hrm, %hle⟩; iapply rmLiveB_to_liveF γf WLb f k; iframe Hrm; ipureintro; exact hle
  iframe Hauth
  iunfold RestDBX
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hraw Hroot
  isplitr; · ipureintro; exact hf
  iintro !> %k %hEM
  icases HconvF $$ %k %hEM with (%hs | ⟨Hrm, %hle⟩)
  · ileft; ipureintro; exact hs
  · iright; iapply rmLiveB_to_liveF γf WLb f k; iframe Hrm; ipureintro; exact hle

/-- A resource of `RestDBX`'s file that does not depend on the file comes out. -/
theorem restDBX_pull {T : Type} (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d : DA) (Rm : w64 → IProp GF)
    (P : T → IProp GF) (W : T → Ino → IProp GF) :
    ⊢ RestDBX c img eqD L d Rm (fun i => iprop(∃ x, P x ∗ W x i)) -∗ ∃ x, P x ∗ RestDBX c img eqD L d Rm (W x) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, ⟨%x, HP, Hf⟩, Hraw, Hroot⟩, Hid⟩
  iexists x
  iframe HP
  iunfold RestDBX
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, M, E
  iframe Hconv H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hraw Hroot
  ipureintro; exact hf

/-- **`RestDBR` from `RestDBX`** at the file of `d`'s data with its certificate. -/
theorem restDB_ofX (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA)
    (D : backend.Data) (hdb : d.db = some D) :
    ⊢ RestDBX c img eqD L d Rm
        (fun i => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(bbolt.fileHoldsMDurCI i D ∗ dbCertS c.γ r D)) -∗
      RestDBR c img eqD r Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, ⟨Hf, Hdc⟩, Hraw, Hroot⟩, Hid⟩
  iunfold RestDBR
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe Hconv H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hf
  exact ⟨a1, a2, a3, a4, a5, hdb, a6, a7⟩

/-- (Data/K1 P2) **`RestDBRP` from `RestDBX`** at the file of `d`'s data with its row at the guard `o`. -/
theorem restDBRP_ofX (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF)
    (d : DA) (D : backend.Data) (hdb : d.db = some D) :
    ⊢ RestDBX c img eqD L d Rm
        (fun i => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(bbolt.fileHoldsMDurCI i D ∗ dbCertP c.γ o r D)) -∗
      RestDBRP c img eqD o r Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, ⟨Hf, Hdc⟩, Hraw, Hroot⟩, Hid⟩
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe Hconv H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hf
  exact ⟨a1, a2, a3, a4, a5, hdb, a6, a7⟩

/-- **`RestDBX` crosses a crash** (`restDB_crash`'s proof with the file's crossing the caller's, `Hcb`). -/
theorem restDBX_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (d : DA) (Rm : w64 → IProp GF) (X Y : Ino → IProp GF) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBX c img eqD L d Rm X -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (∀ (i : Ino) (Dx : List Ino) (J : Ino), ⌜i ∉ Dx⌝ -∗ ⌜V'.now.entry J go!"db" = some (.file i)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx true V' -∗ X i ={⊤}=∗
        Y i ∗ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i :: Dx) true V') ={⊤}=∗
      RestDBX c img eqD L' d Rm Y := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro #Himg HR Hin Hic Hcb
  iunfold RestDBX at HR
  icases HR with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E,
    ⟨%hrd, %ssd, %ssm, %sss, %hln, %hi, %hsn⟩, #Hconv, #Hsdm, #Hsm, #Hsp, Hcd, Htd, Hcm, Htm, -, Hdbn, Hf, Hraw,
    Hroot⟩, #Hid⟩
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%Dc, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  -- the spine at the crashed tree (`dataSpineRestU_crash`'s first steps)
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  have hk : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
  · iunfold Robust.dataSnapOwnJ; iframe Hos; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hk]; iexact Hcp
  -- the probes, as the settled claims keep them
  ihave Htp : iprop(⌜touchP (fun b => hd.cur !! b) ∧ touchP (fun b => hm.cur !! b)⌝) $$ [Htd Htm]
  · iunfold touchLeft at Htd Htm
    icases Htd with (%ht | ⟨%i, %ht, -⟩) <;> icases Htm with (%ht' | ⟨%i', %ht', -⟩) <;> ipureintro <;>
      simp only [touchP] <;> simp_all
  icases Htp with %htp
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1), ((js, NameSet.only [go!"db"], hs), DFrac.own 1)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.cur !! go!".touch" :=
    (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember).trans (ssd K _)
  have eM : V'.now.entry jm go!".touch" = hm.cur !! go!".touch" :=
    (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap).trans (ssm K _)
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" :=
    (hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])).trans (sss K go!"db")
  have htd : touchP (V'.now.entry jd) := by
    have := htp.1; simp only [touchP] at this ⊢; rw [eD]; exact this
  have htm : touchP (V'.now.entry jm) := by
    have := htp.2; simp only [touchP] at this ⊢; rw [eM]; exact this
  have hnms := dataLeftNamesU_entry (T := V'.now) K hln
    (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)))
    (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb)))
  have hdbV : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
  -- the rows at `L'`, the `db` file and the snapshot directory being this arm's
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      (X i) (Y i)
      iprop(∃ M' : GMap w64 backend.Data, ⌜∀ k, M' !! k = snapCrash.keepM V' js E M k⌝ ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
          Rm M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp Hf [Hcb] [Hraw]
    with ⟨%D', HP, Hf', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iintro %Dx %hDx Hr Hf
    have hiD : i ∉ Dx := fun hm => hDx i hm _ hdbV
    imod Hcb $$ %i %Dx %js %hiD %hdbV Hr Hf with ⟨Hf, Hr⟩
    imodintro
    iexists [i]
    simp only [List.singleton_append]
    iframe Hf Hr
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact ⟨fun k => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db k).symm),
        file_ne_of_ne hw hdbV (.inr (by decide))⟩
    · exact ⟨fun k => hDx x h _, hDx x h _⟩
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDirRawM_crash (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R0 js
        (config.snapDirOf c.dd) c.γsd (img L) (img L') Rm Rm M E hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hraw Hsi [] Himg Hk Hr Hdo Hslots with ⟨%D4, %M', %hM', Hraw', Hr⟩
    · iintro !> %j H; iexact H
    imodintro
    iexists D4
    iframe Hr
    iexists M'
    iframe Hraw'
    ipureintro; exact hM'
  icases HP with ⟨%M', %hM', Hraw'⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  imodintro
  iunfold RestDBX
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, i, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), M', E
  isplitr
  · ipureintro
    refine ⟨hrd, namesOf_nil_settled V' hV2 jd _, namesOf_nil_settled V' hV2 jm _, namesOf_nil_settled V' hV2 js _,
      dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, ?_, ?_⟩
    · rw [memberCrash.namesOf_only_cur]; exact hdbV
    · intro j D'
      intro hj
      obtain ⟨k, D'', hk, hE, hMk, heq⟩ := hsn j D' hj
      exact ⟨k, D'', hk, hE, by rw [hM' k, keepM_of_E hE]; exact hMk, heq⟩
  isplitr
  · iintro !> %k %hEM
    have hEM0 : E !! k ≠ none ∧ M !! k ≠ none := ⟨hEM.1, by have := hEM.2; rw [hM' k, keepM_of_E hEM.1] at this; exact this⟩
    iapply Hconv $$ %k %hEM0
  iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hraw' Hroot

/-- **A saved image is below the stored data or held** (`restDB_saved` at `RestDBX`; the fragment at the generation
`L0` of the certificate, the same ghost name at every generation). -/
theorem restDBX_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L L0 : GooseLocalGS GF) (d d0 : DA) (Rm : w64 → IProp GF)
    (X : Ino → IProp GF) (k : w64)
    (hRm : Rm k ⊢ ⌜∀ D : backend.Data, d0.db = some D → uint.nat k ≤ uint.nat (metaIdx D)⌝) :
    ⊢ RestDBX c img eqD L d Rm X -∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L0⟩; snapSaved c.γsd k) -∗
      RestDBX c img eqD L d Rm X ∗
        ⌜(∀ D : backend.Data, d0.db = some D → uint.nat k ≤ uint.nat (metaIdx D)) ∨ d.snaps !! uint.nat k ≠ none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  by_cases hk : ∀ D : backend.Data, d0.db = some D → uint.nat k ≤ uint.nat (metaIdx D)
  · iintro H -
    iframe H
    ipureintro; exact .inl hk
  iintro H Hs0
  ihave #Hs := (show (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L0⟩; snapSaved (GF := GF) c.γsd k) ⊢
    snapSaved c.γsd k from .rfl) $$ Hs0
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %M, %E, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hraw, Hroot⟩, Hid⟩
  ihave Hx := snapCrash.snapDirRawM_saved R (config.snapDirOf c.dd) c.γsd (img L) Rm M E k iprop(True)
    $$ [] [] Hs Hraw
  · iintro - Hrm
    ihave %hrm := hRm $$ Hrm
    exact absurd hrm hk
  · ipureintro; trivial
  icases Hx with ⟨Hraw, -, %D', %hD', -⟩
  have hEM : E !! k ≠ none ∧ M !! k ≠ none := ⟨hD'.1, by simp [hD'.2]⟩
  icases Hconv $$ %k %hEM with (%hsn | Hrm)
  rotate_left
  · ihave %hrm := hRm $$ Hrm
    exact absurd hrm hk
  isplitl
  · iunfold RestDBX
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i, hd, hm, hs, M, E
    iframe Hconv H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hraw Hroot
    ipureintro; exact hf
  · ipureintro; exact .inr hsn

/-- **The open's record crosses a crash** (`bkKc_crash` at `bkRecAt`): its two later credits open it once, its
token closes it on the crashed side, and the file left (a crash record by `backend.dbCrash`, or `Close`'s durable
file) holds one of the payload's pair at the new generation. -/
theorem bkRec_crashF (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (i0 J : Ino) (D : backend.Data)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (P : BParams) (W Pk : BNames → IProp GF)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      bkRecAt (hG := ⟨G, atCtxD L⟩) i0 D KB IC Out gic gout γo P W Pk -∗ token (GF := GF) γo -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ Dl Dn D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ KB Dl Dn ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hl1 Hl2 #Hcr Hrec Htok Hr
  imod (bkRecAt_crash i0 D KB IC Out gic gout γo P W Pk) $$ [Hrec Htok Hl1 Hl2] with Hbody
  · iframe Hrec Htok Hcr Hl1 Hl2
  icases Hbody with (⟨%γd, %Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γd i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists Dl', Dn', D'
    iframe HK Hf' Hr
    ipureintro; exact hD'
  · isimp only [dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dl', Dn', Dn'
    iframe HK Hr
    isplitr; · ipureintro; exact .inr rfl
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf'

/-- **The `ropen` arm crosses a crash** (D10 between the open and the handover; `dcur = daCur d Dl Dn`,
`d' = daRest d Dl D'`): the open's record leaves `D' ∈ {Dl, Dn}` (`bkRec_crashF`) and the directory crosses with it
(`restDBX_crash`); the committed bound, the new records and the certificates (at the WAL's guard) as in the `run`
arm. -/
theorem bornROpen_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) {o : Nat} (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d .ropen -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (MOk (P := skelP) C (dataAOf d) A → MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2)) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf (daCur d Dl Dn))
            (dataAOf (daRest d Dl D')) ∧ (D' = Dl ∨ D' = Dn)⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn g.γb 2)) ∗
        RestDBRP c img eqD (noRecord w') (daRest d Dl D').prov (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hwlw #Hc0 #Hcr #Hgd #Hh Hb #HSD Hin Hic
  imod bornROpen_revive c img eqD L γf g WLb o d $$ Hh Hb with HF
  iunfold bornROpenF at HF
  icases HF with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0, %hd, %hm, %hs, %D, %M, %E, %IC, %Out, %gic, %gout, %γo, %P, %W,
    %Pk, %hf, #Hconv, H1, H2, H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, Hrec, Htok, Hl1, Hl2, #Hlb, Hraw, Hroot⟩, #Hid⟩
  obtain ⟨a1, a2, a3, a4, a5, hdb, a7, a8⟩ := hf
  -- the directory with the open's record in place of the file
  ihave HX : RestDBX c img eqD L d (rmLiveB γf WLb) (fun i => iprop(⌜i = i0⌝ ∗
      bkRecAt (hG := ⟨G, atCtxD L⟩) i0 D (kbStageB c γf g.γb d.prov) IC Out gic gout γo P W Pk ∗ token (GF := GF) γo ∗
      £ 1 ∗ £ 1)) $$ [H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hrec Htok Hl1 Hl2 Hraw Hroot]
  · iunfold RestDBX
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R0, jd, jm, js, i0, hd, hm, hs, M, E
    iframe Hconv H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hraw Hroot
    isplitr; · ipureintro; exact ⟨a1, a2, a3, a4, a5, a7, a8⟩
    isplitr; · ipureintro; rfl
    isplitl [Hrec]; · iexact Hrec
    iframe Htok Hl1 Hl2
  imod restDBX_crash Q L L' V' c img eqD d (rmLiveB γf WLb) _
      (fun i => iprop(∃ x : backend.Data × backend.Data × backend.Data,
        (⌜x.2.2 = x.1 ∨ x.2.2 = x.2.1⌝ ∗ kbStageB c γf g.γb d.prov x.1 x.2.1) ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i x.2.2)) R hfs hdf
      $$ Himg HX Hin Hic [] with HX
  · iintro %i %Dx %J %hiD %hent Hr ⟨%e, Hrec, Htok, Hl1, Hl2⟩
    subst e
    imod bkRec_crashF Q L L' Dx true V' i J D (kbStageB c γf g.γb d.prov) IC Out gic gout γo P W Pk hQ nec hent hiD
      $$ Hl1 Hl2 Hcr Hrec Htok Hr with ⟨%Dl, %Dn, %D', %hD', HK, Hf, Hr⟩
    imodintro
    iframe Hr
    iexists (Dl, Dn, D')
    iframe HK Hf
    ipureintro; exact hD'
  icases restDBX_pull c img eqD L' d (rmLiveB γf WLb) _ _ $$ HX with ⟨%x, ⟨%hD', HK⟩, HX⟩
  obtain ⟨Dl, Dn, D'⟩ := x
  simp only at hD'
  icases kbStageB_pre c γf g.γb d.prov Dl Dn $$ HK with ⟨HK, #Hpre⟩
  icases kbStageB_crash c γf g.γb d.prov Dl Dn w' $$ HK Hgd with ⟨HK, Hfl⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, #HcN, #Hcn⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hfl⟩
  ihave #Hl0 := Hlb $$ %D %hdb
  ihave %h0 := monoNatLbOwn_valid γf 1 f (uint.nat (metaIdx D)) $$ Ha Hl0
  icases restDBX_rm_monoNat c img eqD L' d γf WLb f _ $$ Ha HX with ⟨Ha, HX⟩
  have hcmp : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C1 -∗ ⌜C <+: C1 ∨ C1 <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C1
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
    icases Hc with ⟨Ha, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
    · ipureintro; omega
    · icases restDBX_saved c img eqD L' L d (daCur d Dl Dn) (rmLiveF WLb f) _ x
          (by iintro Hrm; iunfold rmLiveF at Hrm; icases Hrm with ⟨-, -, %hle⟩; ipureintro; intro D0 hD0; simp [daCur] at hD0; subst hD0; omega)
          $$ HX Hx with ⟨-, %hs⟩
      ipureintro
      subst hx
      rcases hs with h | h
      · have := h Dl (by simp [daCur]); omega
      · obtain ⟨D'', hD''⟩ := Option.ne_none_iff_exists'.1 h
        exact hjs ⟨D'', hD''⟩
  -- the committed bound: the longer of the slice's and the payload's
  obtain ⟨C', hCe, hC', hIl, hIn⟩ : ∃ C', (C' = C1 ∨ C' = C) ∧ C <+: C' ∧
      Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn) := by
    rcases hc with h | h
    · exact ⟨C1, .inl rfl, h, hI.1, hI.2.1⟩
    · exact ⟨C, .inr rfl, List.prefix_refl C, Skel.Model.Img_prefix h hI.1, Skel.Model.Img_prefix h hI.2.1⟩
  have hmok : MOk (P := skelP) C (dataAOf d) A → MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2) :=
    fun hM => MOk_bornKeep d hM hpr.2 hdb hC' hIl hIn (by omega) hI.2.2 h2
  have hac := dataAbsCrash_keep d hD'
  ihave #HC' : skelClb c.γ.cl C' $$ []
  · rcases hCe with rfl | rfl
    · iexact Hc1
    · iexact Hc0
  imodintro
  iexists Dl, Dn, D', C'
  iframe HC' Hpre
  isplitr; · ipureintro; exact ⟨hC', hmok, hac, hD'⟩
  -- the file's certificate at the crash state's provenance
  have hdb' : (daRest d Dl D').db = some D' := by simp [daRest]
  have hfD' : f ≤ uint.nat (metaIdx D') := by
    rcases hD' with rfl | rfl <;> omega
  ihave #Hc' : dbCertP (hG := ⟨G, atCtxD L'⟩) c.γ (noRecord w') (daRest d Dl D').prov D' $$ []
  · by_cases hDl : D' = Dl
    · subst hDl
      have hp' : (daRest d D' D').prov = d.prov := by simp [daRest]
      rw [hp']
      iapply (dbCertP_gen G L L' c.γ (noRecord w') d.prov _) $$ HcL
    · have hDn : D' = Dn := hD'.resolve_left hDl
      subst hDn
      have hp' : (daRest d Dl D').prov = none := by simp [daRest, hDl]
      rw [hp']
      ihave #Hn := Hcn $$ %hDl
      iapply (dbCertP_gen G L L' c.γ (noRecord w') none _) $$ Hn
  iapply restDBRP_ofX c img eqD (noRecord w') _ (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') D' hdb'
  iapply restDBX_mono c img eqD L' d (daRest d Dl D') (rmLiveF WLb f) (rmLawW w' (daRest d Dl D')) _ _
    ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2], by simp [daRest]⟩ $$ HX
  · iapply (rmLawW_of_liveF WLb hcG f (daRest d Dl D') (fun D0 hD0 => by rw [hdb'] at hD0; cases hD0; exact hfD')) $$ Hwlw
  · iintro %i Hf
    isplitl [Hf]
    · iexact Hf
    · iexact Hc'

/-! ## The `ren j` arm -/

/-- **`MOk` during the rename, from the floor and the saved images** (the `ren j` arm's records `A2`): each record's
certificate is at most the floor (at most the durable data's index, at most `j`) or a saved image, which the raw
directory holds unless its removal fact (at most the durable data's index) holds, and a file of the directory is a
received image (the converse row). -/
theorem bornRen_h2 (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF)
    (γf : GName) (d : DA) (R : Roots) (A2 : List Nat) (SD : Nat → IProp GF) (j : Nat) (Dn : backend.Data)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) (f : Nat) (Rm : w64 → IProp GF)
    (hRm : ∀ k, Rm k ⊢ ⌜∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)⌝)
    (hdb : d.db = some Dn) (hf : f ≤ uint.nat (metaIdx Dn)) (hle : uint.nat (metaIdx Dn) ≤ j)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗
      □ (∀ k : w64, ⌜E !! k ≠ none ∧ M !! k ≠ none⌝ -∗ ⌜d.snaps !! uint.nat k ≠ none⌝ ∨ Rm k) -∗
      monoNatAuthOwn γf 1 f -∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) Rm M E -∗
      monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) Rm M E ∗
      ⌜∀ j' ∈ A2, (j' ≤ uint.nat (metaIdx Dn) ∨ ∃ D, d.snaps.lookup j' = some D) ∧
        (j' ≤ j ∨ ∃ D, d.snaps.lookup j' = some D)⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HSD #Hconv Ha Hraw
  by_cases h2 : ∀ j' ∈ A2, j' ≤ uint.nat (metaIdx Dn) ∨ ∃ D, d.snaps.lookup j' = some D
  · iframe Ha Hraw
    ipureintro
    intro j' hj
    refine ⟨h2 j' hj, ?_⟩
    rcases h2 j' hj with h | h
    · exact .inl (by omega)
    · exact .inr h
  obtain ⟨j', hj, hc⟩ : ∃ j', j' ∈ A2 ∧ ¬(j' ≤ uint.nat (metaIdx Dn) ∨ ∃ D, d.snaps.lookup j' = some D) :=
    Classical.byContradiction fun hn => h2 fun j hj => Classical.byContradiction fun hc => hn ⟨j, hj, hc⟩
  obtain ⟨hjD, hjs⟩ := not_or.1 hc
  iexfalso
  ihave Hj := HSD $$ %j' %hj
  ihave Hj := hSD j' $$ Hj
  ihave Hc := SDK_floor c.γsd γf f j' $$ Hj Ha
  icases Hc with ⟨-, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
  · ipureintro; omega
  ihave Hs := snapCrash.snapDirRawM_saved R (config.snapDirOf c.dd) c.γsd (img L) Rm M E x iprop(True)
    $$ [] [] Hx Hraw
  · iintro - Hrm
    ihave %hrm := hRm x $$ Hrm
    have := hrm Dn hdb
    ipureintro; omega
  · ipureintro; trivial
  icases Hs with ⟨-, -, %D', %hD', -⟩
  have hEM : E !! x ≠ none ∧ M !! x ≠ none := ⟨hD'.1, by simp [hD'.2]⟩
  icases Hconv $$ %x %hEM with (%hsn | Hrm)
  · ipureintro
    subst hx
    obtain ⟨D'', hD''⟩ := Option.ne_none_iff_exists'.1 hsn
    exact hjs ⟨D'', hD''⟩
  · ihave %hrm := hRm x $$ Hrm
    have := hrm Dn hdb
    ipureintro; omega

/-- **The `ren j` arm crosses a crash** (D1, `storage/backend.go:62-77`; `dcur = d`): the rename of `<j>.snap.db` onto
`db` is kept or lost whole (`bornRen_pairCrash`). Lost, `db` names the old file (`Dn`, at the provenance) and the
image's file is a file of the snapshot directory again (`snapDirRawM_crashK`, its index durably named): `d'` is `d`
without the rename. Kept, `db` names the image's file (`Ds`, at `some j`) and the snapshot directory loses it:
`d' = daRestRen d j Ds`. The removal row's live form becomes the law beside the crashed WAL `w'`. -/
theorem bornRen_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) {o : Nat} (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d : DA) (j : Nat) (R : Roots)
    (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ren j) -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜MOk (P := skelP) C (dataAOf d) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d')⌝ ∗
        RestDB c img eqD d'.prov w' L' d' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #Hwlw #Hh Hb #HSD Hin Hic
  imod bornRen_revive c img eqD L γf g WLb o d j $$ Hh Hb with HF
  iunfold bornRenF at HF
  icases HF with ⟨%Dn, %Ds, %hds, ⟨%R0, %jd, %jm, %js, %i0, %is, %hd, %hm, %xr, %er, %M, %E, %Dl,
    ⟨%hrd, %ssd, %ssm, %hln, %hMj, %hrow⟩, #Hconv, #Hsdm, #Hsm, #Hsp, Hcd, Htd, Hcm, Htm, -, ⟨%dq, Hpath⟩, Hren,
    Hsrc, Hf0, Hfs, HKl, #Hcn, -, #Hcs, ⟨%k, %hk, #Hik⟩, Hraw, Hroot⟩, #Hid⟩
  obtain ⟨hp, hr, hdb, hsj, hle1, hle2⟩ := hds
  -- the new records, against the floor and the saved images (before the crash)
  iunfold kbStageB at HKl
  icases HKl with ⟨%nb, -, -, -, Hfl⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hfl⟩
  icases converse_rm_monoNat (γf := γf) (f := f) (Rm := rmLiveB γf WLb) (E := E) (M := M)
      (P := fun k => d.snaps !! uint.nat k ≠ none) $$ [] Ha Hconv with ⟨Ha, #HconvF⟩
  · iintro !> %k' Hrm; iapply rmLiveB_lb γf WLb k' $$ Hrm
  icases snapCrash.snapDirRawM_rm_monoNat R0 (config.snapDirOf c.dd) c.γsd γf f (img L) (rmLiveB γf WLb) M E
      $$ [] Ha Hraw with ⟨Ha, Hraw⟩
  · iintro !> %k' Hrm; iapply rmLiveB_lb γf WLb k' $$ Hrm
  ihave Hraw := snapCrash.snapDirRawM_monoRm R0 (config.snapDirOf c.dd) c.γsd (img L)
    (fun k' => iprop(rmLiveB γf WLb k' ∗ ⌜uint.nat k' ≤ f⌝)) (rmLiveF WLb f) M E $$ [] Hraw
  · iintro !> %k' ⟨Hrm, %hle⟩; iapply rmLiveB_to_liveF γf WLb f k'; iframe Hrm; ipureintro; exact hle
  ihave #HconvL : □ (∀ k' : w64, ⌜E !! k' ≠ none ∧ M !! k' ≠ none⌝ -∗ ⌜d.snaps !! uint.nat k' ≠ none⌝ ∨ rmLiveF WLb f k') $$ []
  · iintro !> %k' %hEM
    icases HconvF $$ %k' %hEM with (%hs | ⟨Hrm, %hle⟩)
    · ileft; ipureintro; exact hs
    · iright; iapply rmLiveB_to_liveF γf WLb f k'; iframe Hrm; ipureintro; exact hle
  ihave #HL : □ (∀ k', rmLiveF WLb f k' -∗ rmLawW w' d k') $$ []
  · iapply (rmLawW_of_liveF WLb hcG f d (fun D0 hD0 => by rw [hdb] at hD0; cases hD0; exact hfl.2)) $$ Hwlw
  icases bornRen_h2 c img L γf d R0 A2 SD j Dn M E f (rmLiveF WLb f)
      (fun k' => by iintro Hrm; iunfold rmLiveF at Hrm; icases Hrm with ⟨-, -, %hle⟩; ipureintro; intro D0 hD0; rw [hdb] at hD0; cases hD0; omega)
      hdb hfl.2 hle2 hSD $$ HSD HconvL Ha Hraw with ⟨Ha, Hraw, %h2⟩
  have hmok := MOk_bornRen d hM hp hr hdb (List.prefix_refl C) h2
  -- the image's certificate at `L'`, and its agreement with itself
  ihave #Hik' := Himg $$ Hik
  ihave %hDs := Hdet $$ %k %Ds %Ds Hik' Hik'
  -- the crash (`restDBX_crash`'s steps)
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%Dc, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath', HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2'⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2' (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  have hkc : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
  · iunfold Robust.dataSnapOwnJ; iframe Hos; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hkc]; iexact Hcp
  ihave Htp : iprop(⌜touchP (fun b => hd.cur !! b) ∧ touchP (fun b => hm.cur !! b)⌝) $$ [Htd Htm]
  · iunfold touchLeft at Htd Htm
    icases Htd with (%ht | ⟨%i, %ht, -⟩) <;> icases Htm with (%ht' | ⟨%i', %ht', -⟩) <;> ipureintro <;>
      simp only [touchP] <;> simp_all
  icases Htp with %htp
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1)] $$ [Hcd Hcm]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.cur !! go!".touch" :=
    (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember).trans (ssd K _)
  have eM : V'.now.entry jm go!".touch" = hm.cur !! go!".touch" :=
    (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap).trans (ssm K _)
  have htd : touchP (V'.now.entry jd) := by
    have := htp.1; simp only [touchP] at this ⊢; rw [eD]; exact this
  have htm : touchP (V'.now.entry jm) := by
    have := htp.2; simp only [touchP] at this ⊢; rw [eM]; exact this
  have hnms := dataLeftNamesU_entry (T := V'.now) K hln
    (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)))
    (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb)))
  -- the rename, kept or lost whole
  imod bornRen_pairCrash Q L L' Dc true V' c R0 j js i0 is xr er $$ Hsi Hr Hsrc Hren
    with ⟨Hr, %k', %hk', %hs', Hhalf⟩
  obtain ⟨hkj, hpair⟩ := hk'
  have ekk : k' = k := word.unsigned_inj (by have := hkj.trans hk.symm; exact_mod_cast this)
  subst k
  ihave Hx : iprop(∃ (ko : Option (w64 × backend.Data)) (idb : Ino) (Df : backend.Data) (r' : Option Nat),
      ⌜V'.now.entry js go!"db" = some (.file idb) ∧
        (ko = none → idb = is ∧ Df = Ds ∧ r' = some j) ∧
        (∀ x, ko = some x → x = (k', Ds) ∧ idb = i0 ∧ Df = Dn ∧ r' = d.prov)⌝ ∗
      bbolt.fileHoldsMDurC idb Df ∗ dbCertS c.γ r' Df ∗
      snapCrash.reviveG (hG := ⟨G, atCtxD L⟩) R0 (config.snapDirOf c.dd) V' (img L) ko) $$ [Hf0 Hfs Hhalf Hpath]
  · rcases hpair with ⟨hs1, hdb1⟩ | ⟨hs1, hdb1⟩
    · iexists some (k', Ds), i0, Dn, d.prov
      isplitr
      · ipureintro
        refine ⟨hdb1, (fun h => by cases h), fun x hx => ?_⟩
        cases hx; exact ⟨rfl, rfl, rfl, rfl⟩
      iframe Hf0 Hcn
      iunfold snapCrash.reviveG
      iexists js, dq, hs', is
      iframe Hpath Hhalf Hik
      isplitr; · ipureintro; exact hs1
      iapply bbolt.fileHoldsMDurC_S $$ Hfs
    · iexists none, is, Ds, some j
      isplitr
      · ipureintro
        exact ⟨hdb1, fun _ => ⟨rfl, rfl, rfl⟩, fun x hx => by cases hx⟩
      iframe Hfs Hcs
      iunfold snapCrash.reviveG
      iempintro
  icases Hx with ⟨%ko, %idb, %Df, %r', ⟨%hdbV, %hko0, %hko1⟩, Hfile, #Hcert, Hkit⟩
  -- the rows at `L'`
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      (bbolt.fileHoldsMDurC (hG := ⟨G, atCtxD L⟩) idb Df)
      (bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) idb Df)
      iprop(∃ M' : GMap w64 backend.Data, ⌜(∀ i, M' !! i = snapCrash.keepMK V' js E M ko i) ∧
          ∀ i Dj, ko = some (i, Dj) → E !! i ≠ none⌝ ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L') (rmLawW w' d) M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp Hfile [] [Hraw Hkit]
    with ⟨%D', HP, Hf', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iintro %Dx %hDx Hr Hf
    have hiD : idb ∉ Dx := fun hm => hDx idb hm _ hdbV
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx true V' idb hiD ⟨js, go!"db", hdbV⟩ Df $$ Hr Hf
      with ⟨Hf, Hr⟩
    imodintro
    iexists [idb]
    simp only [List.singleton_append]
    iframe Hr
    isplitr
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdbV (.inr (by decide))⟩
      · exact ⟨fun k => hDx x h _, hDx x h _⟩
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDirRawM_crashK (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R0 js
        (config.snapDirOf c.dd) c.γsd (img L) (img L') (rmLiveF WLb f) (rmLawW w' d) M E ko hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hraw Hsi [] Himg Hk Hr Hdo Hslots Hkit with ⟨%D4, %M', %hM', Hraw', Hr⟩
    · iintro %S #HS
      iintro !> %i %hi
      iapply HL
      iapply HS
      ipureintro; exact hi.1
    imodintro
    iexists D4
    iframe Hr
    iexists M'
    iframe Hraw'
    ipureintro; exact hM'
  icases HP with ⟨%M', ⟨%hM', %hkE⟩, Hraw'⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath' [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  ihave #Hcert' := (dbCertS_gen G L L' c.γ r' Df) $$ Hcert
  imodintro
  have hdbN : (namesOf V' js (.only [go!"db"])).cur !! go!"db" = some (.file idb) := by
    rw [memberCrash.namesOf_only_cur]; exact hdbV
  have hset := fun J (h : NameSet) => namesOf_nil_settled V' hV2 J h
  rcases ko with _ | ⟨k2, D2⟩
  · -- kept: `db` names the image's file
    obtain ⟨e1, e2, e3⟩ := hko0 rfl
    subst is Ds r'
    iexists daRestRen d j Df
    isplitr; · ipureintro; exact ⟨hmok, dataAbsCrash_ren d hr hsj⟩
    iunfold RestDB
    iunfold RestDBR
    isplitr; · ipureintro; simp [daRestRen]
    iframe Hid'
    iexists R0, jd, jm, js, idb, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
      namesOf V' js (.only [go!"db"]), Df, M', E
    ihave Hraw' := snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
      (rmLawW w' d) (rmLawW w' (daRestRen d j Df)) M' E $$ [] Hraw'
    · iintro !> %i Hi
      iapply (rmLawW_mono w' d (daRestRen d j Df) (fun k hk D0 hD0 => by
        simp only [daRestRen, Option.some.injEq] at hD0
        subst hD0
        have := hk Dn hdb
        omega) i) $$ Hi
    have hp' : (daRestRen d j Df).prov = some j := rfl
    rw [hp']
    iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hcert' Hraw' Hroot
    isplitr
    · ipureintro
      refine ⟨hrd, hset jd _, hset jm _, hset js _, dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, rfl, hdbN, ?_⟩
      intro j' D' hj'
      have hj'' := (GMap.lookup_delete_Some _ _ _ _).1 hj'
      obtain ⟨k'', D'', hk'', hE, hMk, heq⟩ := hrow j' D' (Ne.symm hj''.1) hj''.2
      refine ⟨k'', D'', hk'', hE, ?_, heq⟩
      rw [hM' k'', snapCrash.keepMK_ne (by rintro ⟨_, h⟩; cases h), keepM_of_E hE]; exact hMk
    · iintro !> %k'' %hEM
      have hMk := hEM.2
      rw [hM' k'', snapCrash.keepMK_ne (by rintro ⟨_, h⟩; cases h), keepM_of_E hEM.1] at hMk
      have hne : j ≠ uint.nat k'' := fun h => hMk (hMj k'' h.symm)
      have hEM0 : E !! k'' ≠ none ∧ M !! k'' ≠ none := ⟨hEM.1, hMk⟩
      icases HconvL $$ %k'' %hEM0 with (%hs | Hrm)
      · ileft; ipureintro
        show (GMap.delete j d.snaps) !! uint.nat k'' ≠ none
        rw [GMap.lookup_delete_ne _ hne]; exact hs
      · iright
        ihave Hrm := HL $$ %k'' Hrm
        iapply (rmLawW_mono w' d (daRestRen d j Df) (fun k hk D0 hD0 => by
          simp only [daRestRen, Option.some.injEq] at hD0
          subst hD0
          have := hk Dn hdb
          omega) k'') $$ Hrm
  · -- lost: `db` names the old file, and the image's file is back in the snapshot directory
    obtain ⟨hx, e1, e2, e3⟩ := hko1 _ rfl
    simp only [Prod.mk.injEq] at hx
    obtain ⟨ek, eD⟩ := hx
    subst k' Ds i0 Dn r'
    ihave Hraw' := snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
      (rmLawW w' d) (rmLawW w' { d with ren := none }) M' E $$ [] Hraw'
    · iintro !> %i Hi
      iapply (rmLawW_mono w' d { d with ren := none } (fun k hk => hk) i) $$ Hi
    iexists { d with ren := none }
    isplitr; · ipureintro; exact ⟨hmok, dataAbsCrash_renLost hp⟩
    iunfold RestDB
    iunfold RestDBR
    isplitr; · ipureintro; exact ⟨hp, rfl⟩
    iframe Hid'
    iexists R0, jd, jm, js, idb, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
      namesOf V' js (.only [go!"db"]), Df, M', E
    iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hcert' Hraw' Hroot
    isplitr
    · ipureintro
      refine ⟨hrd, hset jd _, hset jm _, hset js _, dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, hdb, hdbN, ?_⟩
      intro j' D' hj'
      by_cases hjj : j' = j
      · subst hjj
        have eD : D' = D2 := by
          have := hj'.symm.trans hsj; exact Option.some.inj this
        subst D2
        refine ⟨k2, D', hk, hkE k2 D' rfl, ?_, hDs⟩
        rw [hM' k2]; simp [snapCrash.keepMK]
      · obtain ⟨k'', D'', hk'', hE, hMk, heq⟩ := hrow j' D' hjj hj'
        have hne : ¬ ∃ Dj, some (k2, D2) = some (k'', Dj) := by
          rintro ⟨_, h⟩; cases h; exact hjj (hk''.symm.trans hk)
        refine ⟨k'', D'', hk'', hE, ?_, heq⟩
        rw [hM' k'', snapCrash.keepMK_ne hne, keepM_of_E hE]; exact hMk
    · iintro !> %k'' %hEM
      by_cases hkk : k'' = k2
      · subst k2; ileft; ipureintro; show d.snaps !! uint.nat k'' ≠ none; rw [hk, hsj]; simp
      · have hne : ¬ ∃ Dj, some (k2, D2) = some (k'', Dj) := by
          rintro ⟨_, h⟩; cases h; exact hkk rfl
        have hMk := hEM.2
        rw [hM' k'', snapCrash.keepMK_ne hne, keepM_of_E hEM.1] at hMk
        have hEM0 : E !! k'' ≠ none ∧ M !! k'' ≠ none := ⟨hEM.1, hMk⟩
        icases HconvL $$ %k'' %hEM0 with (%hs | Hrm)
        · ileft; ipureintro; exact hs
        · iright
          ihave Hrm := HL $$ %k'' Hrm
          iapply (rmLawW_mono w' d { d with ren := none } (fun k hk => hk) k'') $$ Hrm

/-! ## The born store's crash law -/

/-- **The born store's crash law, unfolded** (D1, D10; `dataStoreR_crash.spec` at `dataStoreB`, at the WAL's crash
`w` to `w'` as ledger a2f99606a30 item 2 states it: `hcG` and the WAL crash's `WLb` wand): the invariant opened (its
body timeless), the crashed side refuted by the token and closed with it, the abstract state agreeing with the member's
half, the WAL's `WLb` wand passed to each arm (which turns the removal row's live form `rmLiveB γf WLb`, at the arm's
backend floor, into the law `rmLawW w' d'` beside the crashed WAL: `rmLawW_of_liveF`), the at-rest form `RestDBw`
beside `w'` (`ren`'s full-depth `RestDB` by `restDB_w`; `ropen`/`run`'s `RestDBRP` at `noRecord w'` by `restDBRP_w`),
then the sub-state's arm: `rest` (`bornRest_crash`, the data's boot-window bit read against the WAL's half, ledger
42423a0f48c), `ropen`
(`bornROpen_crash`), `ren j` (`bornRen_crash`), `run` (`bornRun_crash`). -/
theorem dataStoreB_crashCore (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (d : DA) (C : List LogEntry) (A A2 : List Nat) (w w' : Robust.WalAbs)
    (hM : MOk (P := skelP) C (dataAOf d) A) (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) -∗ □ bootOpened g.γb -∗
      skelClb c.γ.cl C -∗ dataStoreB c img eqD L g γd γf WLb -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d')⌝ ∗
        (□ ∀ j, ⌜dcur.ren = some j ∨ dcur.prov = some j⌝ -∗ WLb j) ∗
        RestDBw c img eqD w' L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hwlw #Hgd #Hop #Hc0 #HDS Hda #HSD Htok Hcd #Hcr
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, %hpure, #Hh⟩
  obtain ⟨-, hfs, hdf⟩ := hpure
  iunfold dataTokB at Htok
  iinv Hinv with Hb Hclose
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d0, Hw, #Hlr, #Hlp, %n, Hbit, -, %ph, -, Hb⟩
  ihave %e := dataAbsU_agree γd _ _ _ _ $$ Hda Hw
  subst e
  -- (G5, I-DLb) the commit lower bounds at the rename and the provenance; `dcur`'s are `d`'s in every arm
  ihave #Hwl : □ (∀ j, ⌜d.ren = some j ∨ d.prov = some j⌝ -∗ WLb j) $$ []
  · iintro !> %j %hj
    iapply optLb_some WLb j
    rcases hj with hj | hj
    · rw [← hj]; iexact Hlr
    · rw [← hj]; iexact Hlp
  icases Hcd with ⟨⟨%R, Hin⟩, Hic⟩
  ihave #Himg := hImg
  ihave #Hdet := hDet
  cases ph with
  | rest v =>
    imod bornRest_crash Q L L' V' c img eqD γf g WLb n v w w' hcG d R C A A2 SD hfs hdf hM hSD
      $$ Himg Hwlw Hh Hbit Hgd Hop Hb HSD Hin Hic
      with ⟨%hok, HR⟩
    imodintro
    iexists d, d, C
    iframe Hc0 HR
    isplitr; · ipureintro; exact ⟨List.prefix_refl C, hok.1, hok.2⟩
    iexact Hwl
  | ropen =>
    imod bornROpen_crash Q L L' V' c img eqD γf g WLb w w' hcG d R C A A2 SD hfs hdf hQ hSD
      $$ Himg Hwlw Hc0 Hcr Hgd Hh Hb HSD Hin Hic
      with ⟨%Dl, %Dn, %D', %C', #HC', %hok, -, HR⟩
    ihave HR := restDBRP_w c img eqD w' L' _ $$ HR
    imodintro
    iexists daCur d Dl Dn, daRest d Dl D', C'
    iframe HC' HR
    isplitr; · ipureintro; exact ⟨hok.1, hok.2.1 hM, hok.2.2.1⟩
    iintro !> %j %hj
    iapply Hwl
    ipureintro
    first | exact hj | simpa [daCur] using hj
  | ren j =>
    imod bornRen_crash Q L L' V' c img eqD γf g WLb w w' hcG d j R C A A2 SD hfs hdf hM hSD
      $$ Himg Hdet Hwlw Hh Hb HSD Hin Hic
      with ⟨%d', %hok, HR⟩
    ihave HR := restDB_w c img eqD w' L' _ $$ HR
    imodintro
    iexists d, d', C
    iframe Hc0 HR
    isplitr; · ipureintro; exact ⟨List.prefix_refl C, hok.1, hok.2⟩
    iexact Hwl
  | run =>
    imod bornRun_crash Q L L' V' c img eqD γf g WLb w w' hcG d R C A A2 SD hfs hdf hQ hSD
      $$ Himg Hdet Hwlw Hc0 Hcr Hgd Hh Hb HSD Hin Hic
      with ⟨%Dl, %Dn, %D', %C', #HC', %hok, -, HR⟩
    ihave HR := restDBRP_w c img eqD w' L' _ $$ HR
    imodintro
    iexists daCur d Dl Dn, daRest d Dl D', C'
    iframe HC' HR
    isplitr; · ipureintro; exact ⟨hok.1, hok.2.1 hM, hok.2.2.1⟩
    iintro !> %j %hj
    iapply Hwl
    ipureintro
    first | exact hj | simpa [daCur] using hj

end arms

end Skel
end etcd_dist
end EtcdGrove
end Perennial
