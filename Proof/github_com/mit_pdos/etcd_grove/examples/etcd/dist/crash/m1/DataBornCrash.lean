/- Lean-first (no Rocq counterpart).

**The born data store's crash law** (K3 rows D1, D10; I-B, I-L, I-S; the (c) step of D1's plan, kveq HANDOFF
"2026-12-12 (late)"): `dataStoreR_crash.spec` at the born store `dataStoreB` (`DataBorn.lean`), for every sub-state
(`BornPh`) and the crashed disjunct. Each arm's crash lands in K1's `dataAbsCrash`:

* `rest`: the directory crosses unchanged (`restDB_crash`); `dcur = d' = d`;
* `ropen`, `run`: the backend's crash record `(Dl, Dn)` leaves `D' ∈ {Dl, Dn}` (`bkRecAt_crash`, `runB_crash`);
  `dcur = daCur d Dl Dn`, `d' = daRest d Dl D'` (`dataAbsCrash_keep`: the provenance kept exactly when
  the surviving image has the durable image's K1 projection);
* `ren j`: the rename of `<j>.snap.db` onto `db` is kept or lost whole; `dcur = d`, `d'` the directory without the
  rename (`dataAbsCrash`'s first case) or with it done (`daRestRen`, its third case).

This file: the pure assembly of K1's slice `MOk` at the crash (from the frozen state's slice, the payload's committed
bound and the records' certificates turned into stored-index bounds), then the arms.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorReg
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

/-- I-S. Reassemble the crash record of a running backend even during a rename.
A discarded image is covered by the old durable data. A pending rename additionally
retains its source and every higher image. The floor bounds new records independently
of how far the old backend's timer has advanced. -/
theorem MOk_bornKeepK (d : DA) {T : Nat → Prop} {C C' : List LogEntry} {A A2 : List Nat} {D0 Dl Dn : backend.Data}
    (hT : ∀ j, ¬ T j → j ≤ uint.nat (metaIdx Dl))
    (hM : MOk (P := skelP) C (dataAOf d) A)
    {f : Nat} (hf : f ≤ uint.nat (metaIdx Dl))
    (hren : ∀ k, d.ren = some k → f ≤ k ∧ ∀ j, k ≤ j → T j)
    (hdb : d.db = some D0) (hCC : C <+: C')
    (hl : Img skelP C' (dataOf Dl)) (hn : Img skelP C' (dataOf Dn))
    (h0l : uint.nat (metaIdx D0) ≤ uint.nat (metaIdx Dl)) (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn))
    (h2 : ∀ j ∈ A2, j ≤ f ∨ d.snaps !! j ≠ none) :
    MOk (P := skelP) C' (dataAOf (daCur { d with snaps := snapsKeep T d.snaps } Dl Dn)) (A ++ A2) := by
  classical
  obtain ⟨⟨-, hBs⟩, hc, -, hS, hR⟩ := hM
  have keep (j : Nat) (ht : T j) (hs : Skel.Model.snapsHas (dataAOf d) j) :
      Skel.Model.snapsHas (dataAOf (daCur { d with snaps := snapsKeep T d.snaps } Dl Dn)) j := by
    obtain ⟨D, hD⟩ := hs
    exact ⟨D, by simpa [daCur, snapsKeep_lookup, ht] using hD⟩
  have saved (j : Nat) (h : d.snaps !! j ≠ none) : Skel.Model.snapsHas (dataAOf d) j := by
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨dataOf D, by simp [hD]⟩
  refine MOk_of_backendHalf { d with snaps := snapsKeep T d.snaps } C' (A ++ A2) hl hn (fun j D h => ?_)
    (fun j hj => ?_) (fun k hk => ?_)
  · have h' : (dataAOf d).snaps j = some D := by
      have h1 : ((snapsKeep T d.snaps) !! j).map dataOf = some D := by simpa [daCur] using h
      rw [snapsKeep_lookup] at h1
      by_cases hTj : T j
      · rw [if_pos hTj] at h1; simpa using h1
      · rw [if_neg hTj] at h1; cases h1
    exact ⟨Skel.Model.Img_prefix hCC (hBs j D h'), hc j D h'⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · rcases hS j hA with hall | ⟨D, hD⟩
      · have := hall (dataOf D0) (.inl (by simp [hdb]))
        exact dbOK_daCur_of_le _ hln (by simp only [dataOf] at this; omega)
      · by_cases hTj : T j
        · exact .inr (keep j hTj ⟨D, hD⟩)
        · exact dbOK_daCur_of_le _ hln (hT j hTj)
    · rcases h2 j hA2 with h | h
      · exact dbOK_daCur_of_le _ hln (Nat.le_trans h hf)
      by_cases hTj : T j
      · exact .inr (keep j hTj (saved j h))
      · exact dbOK_daCur_of_le _ hln (hT j hTj)
  · obtain ⟨hfk, hkeep⟩ := hren k hk
    obtain ⟨hsrc, hrest⟩ := hR k hk
    refine ⟨keep k (hkeep k (Nat.le_refl k)) hsrc, fun j hj => ?_⟩
    by_cases hjk : j ≤ k
    · exact .inl hjk
    right
    apply keep j (hkeep j (by omega))
    rcases List.mem_append.1 hj with hA | hA2
    · exact (hrest j hA).resolve_left hjk
    · exact saved j ((h2 j hA2).resolve_left (by omega))

/-- `daCur` at one data that is already `db` with nothing pending is the state itself. -/
theorem daCur_self {d : DA} {D : backend.Data} (hdb : d.db = some D) (hp : d.pend = none) : daCur d D D = d := by
  rw [daCur_same]; cases d; simp_all

/-- I-S. Recovery has a closed backend, so the same argument keeps every image. -/
theorem MOk_bornRen (d : DA) {C : List LogEntry} {A A2 : List Nat} {Dn : backend.Data} {j f : Nat}
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hp : d.pend = none) (hren : d.ren = some j) (hdb : d.db = some Dn)
    (hf : f ≤ uint.nat (metaIdx Dn)) (hj : f ≤ j)
    (h2 : ∀ k ∈ A2, k ≤ f ∨ d.snaps !! k ≠ none) :
    MOk (P := skelP) C (dataAOf d) (A ++ A2) := by
  have hi := hM.1.1 (dataOf Dn) (.inl (by simp [hdb]))
  have hm := MOk_bornKeepK (T := fun _ => True) d (by simp) hM hf
    (fun k hk => ⟨by rw [hren] at hk; cases hk; exact hj, by simp⟩)
    hdb (List.prefix_refl C) hi hi (Nat.le_refl _) (Nat.le_refl _) h2
  simpa only [snapsKeep_true, daCur_self hdb hp] using hm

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
floor `f` (record 0, or the floor's lower bound), or (ledger 87151a29347) the data store recorded it (its receipt at
`γf`, `snapRecF`). -/
theorem SDK_floor (γs γf : GName) (f j : Nat) :
    ⊢ Robust.SDK (bkImage.srvSnapSd γs γf) j -∗ monoNatAuthOwn (GF := GF) γf 1 f -∗
      monoNatAuthOwn γf 1 f ∗ (⌜j ≤ f⌝ ∨ ∃ x : w64, ⌜uint.nat x = j⌝ ∗ bkImage.snapRecF γf x) := by
  iintro Hs Ha
  iunfold Robust.SDK at Hs
  icases Hs with (%h0 | ⟨%x, %hx, #Hx⟩)
  · iframe Ha; ileft; ipureintro; omega
  · iunfold bkImage.srvSnapSd at Hx
    icases Hx with (⟨#Hx, -⟩ | #Hx)
    · iframe Ha; iright; iexists x; iframe Hx; ipureintro; exact hx
    · ihave %h := monoNatLbOwn_valid γf 1 f (uint.nat x) $$ Ha Hx
      iframe Ha; ileft; ipureintro; omega


variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B. Keep the certificate for the bytes that survived. Projection equality affects only provenance. -/
theorem dbCertP_daRest (d : DA) (Dl Dn D' : backend.Data) (h : D' = Dl ∨ D' = Dn) (γ : SrvRaft) (o : Prop) :
    dbCertP (GF := GF) γ o d.prov Dl ∗ dbCertP γ o d.prov Dn ∗
      (⌜dataOf Dn ≠ dataOf Dl⌝ → dbCertP γ o none Dn) ⊢ dbCertP γ o (daRest d Dl D').prov D' := by
  iintro ⟨#Hl, #Hn, #Hch⟩
  rcases h with rfl | rfl
  · simp only [daRest, ite_true]; iexact Hl
  by_cases he : dataOf D' = dataOf Dl
  · simp only [daRest, he, ite_true]; iexact Hn
  simp only [daRest, ite_eq_right he]
  iapply Hch $$ %he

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

/-- (I-S; ledger 87151a29347) **A record's certificate against the floor and the store's recorded row**: record `j` is
at most the floor `f`, or a held image of `d` (its receipt names a recorded index: held, or removed and so at most the
floor). -/
theorem SDK_rec (L : GooseLocalGS GF) (γs γrc γf : GName) (WLb : Nat → IProp GF) (d : DA) (f j : Nat) (hrc : rcAtF γf γrc) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ Robust.SDK (bkImage.srvSnapSd γs γf) j -∗ monoNatAuthOwn (GF := GF) γf 1 f -∗ recRowB γrc γf WLb d -∗
      monoNatAuthOwn γf 1 f ∗ recRowB γrc γf WLb d ∗ ⌜j ≤ f ∨ d.snaps !! j ≠ none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hs Ha Hrow
  icases SDK_floor γs γf f j $$ Hs Ha with ⟨Ha, (%hjf | ⟨%x, %hx, #Hx⟩)⟩
  · iframe Ha Hrow; ipureintro; exact .inl hjf
  · icases recRowB_rec γrc γf WLb d x hrc $$ Hrow Hx with ⟨Hrow, (%hs | #Hrm)⟩
    · iframe Ha Hrow; ipureintro; subst hx; exact .inr hs
    · ihave %hle := rmLiveB_floor γf WLb f x $$ Ha Hrm
      iframe Ha Hrow; ipureintro; omega

/-- I-B, I-F, I-S. A crash during the live rename uses the old backend's
commit record even if the rename survived. Read both names at one crash
cut. Only the inode selected by that cut is transferred as the backend.
A lost rename instead puts the snapshot file back in the directory kit.
The filter keeps the source even when the old timer has passed its index. -/
theorem bornRunRen_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dc : List Ino)
    (V' : Hist) (c : DataNU) (R : Roots) (k : w64) (js i0 is : Ino) (xr : Nat) (er : Fs.LogEntry)
    (img : w64 → backend.Data → IProp GF) (Ds : backend.Data) (dq : DFrac)
    (KB : backend.Data → backend.Data → IProp GF) (γt : GName)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (d : DA) (u : Nat) (hu : u < uint.nat k) (hr : d.ren = some (uint.nat k))
    (hs : d.snaps.lookup (uint.nat k) = some Ds) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let d0 := fun Dl : backend.Data =>
      { d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps };
    ⊢ osSharedInv (L := atCtxD L) R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dc true V' -∗
      bornRenSrc c L (uint.nat k) js is xr er -∗ Robust.dataRenName js i0 is xr er -∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) dq js -∗ □ img k Ds -∗
      bbolt.fileHoldsMDurC is Ds -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      runCrashB L i0 KB γt -∗ token γt ={⊤}=∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dc true V' ∗
      ∃ (Dl Dn : backend.Data) (ko : Option (w64 × backend.Data)) (idb : Ino),
        KB Dl Dn ∗ ⌜V'.now.entry js go!"db" = some (.file idb)⌝ ∗
        snapCrash.reviveG R (config.snapDirOf c.dd) V' img ko ∗
        ∀ Dx : List Ino, ⌜idb ∉ Dx⌝ -∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx true V' ={⊤}=∗
          ∃ (D' : backend.Data) (d' : DA),
            ⌜Skel.Model.dataAbsCrash skelP (dataAOf (daCur (d0 Dl) Dl Dn)) (dataAOf d') ∧
              d'.db = some D' ∧
              ((ko = some (k, Ds) ∧ idb = i0 ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest (d0 Dl) Dl D') ∨
               (ko = none ∧ idb = is ∧ D' = Ds ∧ d' = daRestRen (d0 Dl) (uint.nat k) Ds))⌝ ∗
            bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) idb D' ∗
            crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (idb :: Dx) true V' := by
  classical
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro d0
  iintro #Hsi Hr Hsrc Hdb Hp #Hi Hs Hlc #Hcr Hci Htk
  imod runCrashB_file Q L L' true V' i0 js KB γt hQ nec
    $$ Hlc Hcr Hci Htk with ⟨%Dl, %Dn, HK, Hold⟩
  imod bornRen_pairCrash Q L L' Dc true V' c R (uint.nat k) js i0 is xr er $$ Hsi Hr Hsrc Hdb
    with ⟨Hr, %k', ⟨%he, %hpair⟩, %hn, Hn⟩
  have ek : k' = k := word.unsigned_inj (by exact_mod_cast he)
  subst k'
  imodintro
  iframe Hr
  rcases hpair with ⟨hsrc, hdb⟩ | ⟨_, hdb⟩
  · iexists Dl, Dn, some (k, Ds), i0
    iframe HK
    isplitr; · ipureintro; exact hdb
    isplitl [Hp Hn Hs]
    · iunfold snapCrash.reviveG
      iexists js, dq, hn, is
      iframe Hp Hn Hi
      isplitr; · ipureintro; exact hsrc
      iapply bbolt.fileHoldsMDurC_S $$ Hs
    iintro %Dx %hx Hr
    imod Hold $$ %Dx %hdb %hx Hr with ⟨%D', %he, Hf, Hr⟩
    imodintro
    iexists D', daRest (d0 Dl) Dl D'
    iframe Hf Hr
    ipureintro
    exact ⟨dataAbsCrash_keep (d0 Dl) he, rfl, .inl ⟨rfl, rfl, he, rfl⟩⟩
  · iexists Dl, Dn, none, is
    iframe HK
    isplitr; · ipureintro; exact hdb
    isplitr; · iunfold snapCrash.reviveG; iempintro
    iintro %Dx %hx Hr
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx true V' is hx ⟨js, go!"db", hdb⟩ Ds
      $$ Hr Hs with ⟨Hf, Hr⟩
    imodintro
    iexists Ds, daRestRen (d0 Dl) (uint.nat k) Ds
    iframe Hr
    isplitr
    · ipureintro
      refine ⟨dataAbsCrash_ren (daCur (d0 Dl) Dl Dn) hr ?_, rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
      show snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps !! uint.nat k = some Ds
      rw [snapsKeep_lookup]
      split
      · exact hs
      · omega
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf

/-- I-S. The same certificate covers running commits and pending renames. -/
theorem born_records (L : GooseLocalGS GF) (γs γrc γf : GName) (WLb : Nat → IProp GF) (d : DA) (A2 : List Nat)
    (SD : Nat → IProp GF) (f : Nat) (hrc : rcAtF γf γrc)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd γs γf) j)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ monoNatAuthOwn (GF := GF) γf 1 f -∗ recRowB γrc γf WLb d -∗
      monoNatAuthOwn γf 1 f ∗ recRowB γrc γf WLb d ∗ ⌜∀ j ∈ A2, j ≤ f ∨ d.snaps !! j ≠ none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HSD Ha Hrow
  by_cases h : ∀ j ∈ A2, j ≤ f ∨ d.snaps !! j ≠ none
  · iframe Ha Hrow; ipureintro; exact h
  obtain ⟨j, hj, hn⟩ : ∃ j ∈ A2, ¬(j ≤ f ∨ d.snaps !! j ≠ none) :=
    Classical.byContradiction fun hn => h fun j hj => Classical.byContradiction fun hc => hn ⟨j, hj, hc⟩
  iexfalso
  ihave Hj := HSD $$ %j %hj
  ihave Hj := hSD j $$ Hj
  icases SDK_rec L γs γrc γf WLb d f j hrc $$ Hj Ha Hrow with ⟨-, -, %hs⟩
  ipureintro; exact hn hs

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

/-- `RestDBwP`'s state has nothing pending and no rename. -/
theorem restDBwP_pr (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) {P : Option ProbeW} {K : Option LinkW} {Sp : Option (Ino × NamesH)} :
    ⊢ RestDBwP c img eqD o W Rm L d P K Sp -∗ RestDBwP c img eqD o W Rm L d P K Sp ∗ ⌜d.pend = none ∧ d.ren = none⌝ := by
  iintro H
  iunfold RestDBwP at H
  icases H with ⟨%hpr, H⟩
  isplitl
  · iunfold RestDBwP; iframe H; ipureintro; exact hpr
  · ipureintro; exact hpr

/-- (I-S, D64) **Extract `uint.nat k ≤ f` into `RestDBwP`'s `rmLiveB` removal row and converse snaps row** without
consuming `monoNatAuthOwn γf 1 f`. -/
theorem restDBwP_rm_monoNat (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop)
    (γf : GName) (WLb : Nat → IProp GF) (f : Nat) (L : GooseLocalGS GF) (d : DA) {P : Option ProbeW}
    {K : Option LinkW} {Sp : Option (Ino × NamesH)} :
    ⊢ monoNatAuthOwn (GF := GF) γf 1 f -∗ RestDBwP c img eqD o W (rmLiveB γf WLb) L d P K Sp -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗ RestDBwP c img eqD o W (rmLiveF WLb f) L d P K Sp := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hauth H
  iunfold RestDBwP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    iframe Hauth
    iunfold RestDBwP
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, none, M, E
    isimp only [orow_none]
    iframe Hl0 Hl1 Hos Hroot
    ipureintro; simpa using hf
  · isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hss, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    icases snapCrash.rawRow_rm_monoNat Sp R (config.snapDirOf c.dd) c.γsd γf f (img L) (rmLiveB γf WLb) M E
        $$ [] Hauth Hraw with ⟨Hauth, Hraw⟩
    · iintro !> %k Hrm; iapply rmLiveB_lb γf WLb k $$ Hrm
    ihave Hraw := snapCrash.rawRow_monoRm Sp R (config.snapDirOf c.dd) c.γsd (img L)
      (fun k => iprop(rmLiveB γf WLb k ∗ ⌜uint.nat k ≤ f⌝)) (rmLiveF WLb f) M E $$ [] Hraw
    · iintro !> %k ⟨Hrm, %hle⟩; iapply rmLiveB_to_liveF γf WLb f k; iframe Hrm; ipureintro; exact hle
    iframe Hauth
    iunfold RestDBwP
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E
    iframe Hl0 Hl1 Hroot
    isplitr; · ipureintro; exact hf
    isimp only [orow_some]
    iexists u, nl
    iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
    ipureintro; exact hss

/-- (I-S; WAL lead 36) **The `rest` arm holds a backend past the boot rest**: its boot pin's facts (a WAL with no record
at stage 0, a backend whenever the WAL has a record) give `d.db = none → n = 0`. -/
theorem dataBodyB_rest_dbNone (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (d : DA) (v : Option (Ino × NamesH × NamesH))
    (p : Option ProbeW) (k : Option LinkW) (sp : Option (Ino × NamesH)) (hd : Bool) :
    dataBodyB c eqD L γf g WLb n d (.rest v p k sp hd) ⊢
      dataBodyB c eqD L γf g WLb n d (.rest v p k sp hd) ∗ ⌜d.db = none → n = 0⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [dataBodyB]
  iintro ⟨Hr, HK, Hb, %w0, #Hp, %h⟩
  isplitl [Hr HK Hb]
  · iframe Hr HK Hb; iexists w0; iframe Hp; ipureintro; exact h
  · ipureintro; exact fun hdb => (h.2.1 hdb).1

/-- **The `rest` arm crosses a crash** (D1; `dcur = d' = d`; ledger 42423a0f48c): `RestDBw` beside the crashed WAL `w'`
at `L'` by `restDBwP_crash`: the image row's guard, the data's bit open (`n = 0`), becomes `noRecord w'` by the bit's
authority and the WAL's half `□ (⌜¬ noRecord w'⌝ → bootClosed g.γb)` (`bootBit_noRecord`), the removal row's live
form the law beside `w'` by the store's conversion `HL`; and K1's slice at the frozen bound `C` with the new records
`A2` (their certificates against the floor and the saved images; every record safe when `d` holds no backend). -/
theorem bornRest_crashN (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF)
    (n : Nat) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW)
    (k : Option LinkW) (sp : Option (Ino × NamesH)) (hd : Bool := false)
    (w' : Robust.WalAbs)
    (d : DA) (R : Roots)
    (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (pw : Prop) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      rmCrashLaw WLb NR w' -∗
      dataHandB c img L γf WLb g -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; monoNatAuthOwn g.γb (1 : Qp).half n) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ bootOpened g.γb)) -∗
      dataBodyB c eqD L γf g WLb n d (.rest v p k sp hd) -∗ recRowB g.γrc γf WLb d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=> ⌜MOk (P := skelP) C (dataAOf d) (A ++ A2) ∧
        Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d)⌝ ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf d pw) ∗
      RestDBwN c img eqD NR w' L' d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #HrmF #Hh Hbit #Hgd #Hop Hb Hrow #HSD Hin Hic #Hpw
  iunfold rmCrashLaw at HrmF
  -- (Data/K1 step 4) past the boot rest: no removal window
  icases bootOpened_pos g.γb _ n $$ [Hbit] with ⟨Hbit, %hpos⟩
  · iframe Hbit Hop
  ihave %hn := bootBit_noRecord g.γb _ n w' $$ [Hbit]
  · iframe Hbit Hgd
  icases dataBodyB_rest_dbNone c eqD L γf g WLb n d v p k sp hd $$ Hb with ⟨Hb, %hdbn⟩
  iunfold RestDBwN
  ihave H := bornRest_join c img eqD L γf g WLb n v p d k sp hd $$ [Hb]
  · iframe Hh Hb
  iunfold bornRestF at H
  icases H with ⟨HR, HK⟩
  icases restDBwP_pr c img eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L d $$ HR with ⟨HR, %hpr⟩
  ihave #Hid : □ (∀ k, rmLawWN (GF := GF) NR w' d k -∗ rmLawWN NR w' d k) $$ []
  · iintro !> %k H; iexact H
  cases hdb : d.db with
  | none =>
    -- past the boot rest the arm holds a backend (its boot pin)
    exact absurd (hdbn hdb) (by omega)
  | some D =>
    isimp only [orow_some] at HK
    iunfold dsKBFZ at HK
    icases HK with ⟨-, Hfl⟩
    iunfold bornFloorZ at Hfl
    icases Hfl with ⟨%f, Ha, %hf⟩
    iunfold floorAuth at Ha
    icases Ha with ⟨Ha, #Hnz⟩
    icases restDBwP_rm_monoNat c img eqD (n < 3) (bornWin v n) γf WLb f L d $$ Ha HR with ⟨Ha, HR⟩
    ihave #HL : □ (∀ k, rmLiveF WLb f k -∗ rmLawWN NR w' d k) $$ []
    · iintro !> %k Hl; iapply HrmF $$ %f %d %(fun D0 hD0 => by rw [hdb] at hD0; cases hD0; exact hf.1) %k Hl
    by_cases h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx D) ∨ ∃ D', d.snaps.lookup j = some D'
    · -- (I-S; WAL lead 36) the floor retired beside the data the crash keeps
      imod floorRet_freezeNz ⊤ γf g.γrc WLb f d d pw hrc (fun j hj => .inr ⟨D, hdb, by have := hf.1; omega⟩)
          (fun j hj => ⟨.inr (.inr hj), fun _ => .inr hj⟩) $$ [Ha Hrow] with #HFR
      · iframe Ha Hrow Hpw Hnz
      imod restDBwP_crash Q L L' V' c img eqD hn (bornWin v n) noWin (v ≠ none ∧ n = 0)
        (fun _ _ h hu => bornWin_open h hu) (fun _ => rfl) (rmLiveF WLb f) (rmLawWN NR w' d) (rmLawWN NR w' d) d R hfs
        hdf $$ Himg HL Hid HR Hin Hic with HR
      icases HR with (HR | ⟨%hW, -⟩)
      rotate_left
      · exact absurd hW.1.2 (by omega)
      imodintro
      iframe HR HFR
      ipureintro
      exact ⟨MOk_bornRest d hM hpr.1 hpr.2 hdb h2, dataAbsCrash_rest hpr.1 hpr.2⟩
    obtain ⟨j, hj, hc⟩ : ∃ j, j ∈ A2 ∧ ¬(j ≤ uint.nat (metaIdx D) ∨ ∃ D', d.snaps.lookup j = some D') :=
      Classical.byContradiction fun hn => h2 fun j hj => Classical.byContradiction fun hc => hn ⟨j, hj, hc⟩
    obtain ⟨hjD, hjs⟩ := not_or.1 hc
    iexfalso
    ihave Hj := HSD $$ %j %hj
    ihave Hj := hSD j $$ Hj
    icases SDK_rec L c.γsd g.γrc γf WLb d f j hrc $$ Hj Ha Hrow with ⟨Ha, Hrow, %hs⟩
    ipureintro
    rcases hs with h | h
    · omega
    · obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.1 h
      exact hjs ⟨D', hD'⟩

theorem bornRest_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW)
    (k : Option LinkW) (sp : Option (Ino × NamesH)) (hd : Bool := false)
    (w w' : Robust.WalAbs) (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w'))
    (d : DA) (R : Roots)
    (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (pw : Prop) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      dataHandB c img L γf WLb g -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; monoNatAuthOwn g.γb (1 : Qp).half n) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ bootOpened g.γb)) -∗
      dataBodyB c eqD L γf g WLb n d (.rest v p k sp hd) -∗ recRowB g.γrc γf WLb d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=> ⌜MOk (P := skelP) C (dataAOf d) (A ++ A2) ∧
        Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d)⌝ ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf d pw) ∗
      RestDBw c img eqD w' L' d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hwlw #Hh Hbit #Hgd #Hop Hb Hrow #HSD Hin Hic #Hpw
  ihave #HrcL := rmCrashLaw_of_wlb WLb hcG $$ Hwlw
  rw [← RestDBwN_false]
  iapply bornRest_crashN Q L L' V' c img eqD γf g WLb (fun _ => iprop(False)) n v p k sp hd w' d R C A A2 SD hfs hdf hM hSD hrc
    pw $$ Himg HrcL Hh Hbit Hgd Hop Hb Hrow HSD Hin Hic Hpw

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
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hdc := Hc $$ %D %hf.2.2.2.2.2.1 Hdc
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) Rm1 Rm2 M E $$ Hrm Hraw
  iunfold RestDBR
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hf
  refine ⟨a1, a2, a3, a4, a5, edb ▸ a6, a7, ?_⟩
  rw [esn]; exact a8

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
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  ihave Hdc := Hc $$ %D %hf.2.2.2.2.2.1 Hdc
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) Rm1 Rm2 M E $$ Hrm Hraw
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hf
  refine ⟨a1, a2, a3, a4, a5, edb ▸ a6, a7, ?_⟩
  rw [esn]; exact a8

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
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  icases snapCrash.snapDirRawM_rm_monoNat R (config.snapDirOf c.dd) c.γsd γf f (img L) Rm M E
      $$ HrmF Hauth Hraw with ⟨Hauth, Hraw⟩
  iframe Hauth
  iunfold RestDBR
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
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
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  icases snapCrash.snapDirRawM_rm_monoNat R (config.snapDirOf c.dd) c.γsd γf f (img L) Rm M E
      $$ HrmF Hauth Hraw with ⟨Hauth, Hraw⟩
  iframe Hauth
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro; exact hf

/-- (I-S; ledger d5730d0312c) **`RestDBRP`'s removal facts converted under a frame** (`snapDirRawM_monoRmF`): the
run arm's crash turns the generation's removal facts `rmTB` into the live law with the taken-index row. -/
theorem restDBRP_monoRmF (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat) (Rm Rm' : w64 → IProp GF)
    [∀ k, Persistent (Rm' k)] (F : IProp GF) (L : GooseLocalGS GF) (d : DA) :
    ⊢ □ (∀ k, F -∗ Rm k -∗ F ∗ Rm' k) -∗ F -∗ RestDBRP c img eqD o r Rm L d -∗
      F ∗ RestDBRP c img eqD o r Rm' L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hm HF H
  iunfold RestDBRP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, Hdc, Hraw, Hroot⟩, Hid⟩
  icases snapCrash.snapDirRawM_monoRmF R (config.snapDirOf c.dd) c.γsd (img L) Rm Rm' M E F
      $$ Hm HF Hraw with ⟨HF, Hraw⟩
  iframe HF
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro; exact hf

/-- `dataRunB`'s state has nothing pending and no rename. -/
theorem dataRunB_saved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat)
    (L : GooseLocalGS GF) (d : DA) (KB : backend.Data → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (ko : Option (w64 × backend.Data)) :
    ⊢ dataRunB c img eqD o r L d KB Rm ko -∗ dataRunB c img eqD o r L d KB Rm ko ∗ ⌜d.pend = none ∧ d.ren = none⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold dataRunB at H
  icases H with ⟨%hpr, Hx, #H1, Hid⟩
  isplitl [Hx Hid]
  · iunfold dataRunB
    iframe Hx H1 Hid
    ipureintro; exact hpr
  ipureintro; exact hpr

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

/-- (I-S; codex-1 #92 7681996502, WAL lead 82) **The `ropen` arm's opening receipt against the payload's cap**: a lower
bound of the cap `γc` at `k` is at most the stored index of the payload's durable data `Dl`. -/
theorem kbStageB_capLb (L : GooseLocalGS GF) (c : DataNU) (γc γb : GName) (r : Option Nat) (Dl Dn : backend.Data)
    (k : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ kbStageB c γc γb r Dl Dn -∗ monoNatLbOwn γc k -∗
      kbStageB c γc γb r Dl Dn ∗ ⌜k ≤ uint.nat (metaIdx Dl)⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro HK #Hk
  iunfold kbStageB at HK
  icases HK with ⟨%n, Hb, HK, %hn, Hc⟩
  ihave %hv := monoNatLbOwn_valid γc 1 (uint.nat (metaIdx Dl)) k $$ Hc Hk
  isplitl [Hb HK Hc]
  · iunfold kbStageB; iexists n; iframe Hb HK Hc; ipureintro; exact hn
  · ipureintro; exact hv.2

/-- (I-S; ledger 303b2db0e62) **The payload refutes the removal of an index above its durable data**: the live removal
law `rmLiveB γf WLb k` gives the floor at least `k`, and the payload's floor (`bornFloor`) is at most `metaIdx Dl`. -/
theorem kbStageB_rmLive_above (L : GooseLocalGS GF) (c : DataNU) (γf γc γb : GName) (r : Option Nat)
    (WLb : Nat → IProp GF) (Dl Dn : backend.Data) (k : w64) (h : uint.nat (metaIdx Dl) < uint.nat k) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ floorRowB γf γc -∗ kbStageB c γc γb r Dl Dn -∗ rmLiveB γf WLb k -∗ False := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hfr HK Hrm
  iunfold kbStageB at HK
  icases HK with ⟨%n, -, HK, -, Hc⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, -, %hI, -⟩
  icases floorRowB_floor γf γc Dl Dn hI.2.2 $$ Hfr Hc with ⟨Hfl, -⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  ihave #Hlb := rmLiveB_lb γf WLb k $$ Hrm
  ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Ha Hlb
  ipureintro; have := hv.2; omega

/-- (I-S; WAL lead 89) **A removal's receipt at a positive index makes the floor positive**: the live removal law
`rmLiveB γf W k` gives the floor at least `k` (the payload's floor row), and a positive floor its witness
`floorNz γf` (`floorAuth`'s row). -/
theorem kbStageB_rmLive_nz (L : GooseLocalGS GF) (c : DataNU) (γf γc γb : GName) (r : Option Nat)
    (WLb : Nat → IProp GF) (Dl Dn : backend.Data) (k : w64) (h : 0 < uint.nat k) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ floorRowB γf γc -∗ kbStageB c γc γb r Dl Dn -∗ rmLiveB γf WLb k -∗ floorNz γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hfr HK Hrm
  iunfold kbStageB at HK
  icases HK with ⟨%n, -, HK, -, Hc⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, -, %hI, -⟩
  icases floorRowB_floor γf γc Dl Dn hI.2.2 $$ Hfr Hc with ⟨Hfl, -⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  ihave #Hlb := rmLiveB_lb γf WLb k $$ Hrm
  ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Ha Hlb
  iapply Hnz
  ipureintro; have := hv.2; omega

/-- **The `run` arm crosses a crash** (D10; `dcur = daCur d Dl Dn`, `d' = daRest d Dl D'`): the backend's commit
invariant leaves `D' ∈ {Dl, Dn}` and `RestDB` beside the crashed WAL `w'` at `L'` (`runB_crash` + `restDBRP_rm_monoNat`
at `dsKBF`'s floor `f`), the payload's committed bound joined with the slice's (`Clb_cmp`), the new records against
the floor and the saved images. (Data/K1 P2) The payload's rows at the actual pair are at the WAL's guard
(`kbStageB_crash`: the commit owner's stage share and the WAL's half `□ (⌜¬ noRecord w'⌝ → bootClosed g.γb)`), so the
post is `RestDBRP` at `noRecord w'`; the pending data's row at no provenance is the payload's (D1 (c) issue 6). (Ledger
303b2db0e62, ruling 2 option (i)) The snapshot directory is at the live removal law `rmLiveB γf WLb`, so the crash keeps
the held images the filter `S Dl` selects, each refuted for removal by the payload (`Hnr`), and drops the others, each
at most `Dl`'s index (`hS`): `dcur` and the outcome are at `{d with snaps := snapsKeep (S Dl) d.snaps}`. (Ledger "the
live install's lend", data-r5 lead 4) At any install in flight `x`: the lend record revives the taken image, and the
taken-index row turns every other removal fact into the live law (`takeRowB_rmW`). -/
theorem bornRun_crashN (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF) {o : Nat}
    (w' : Robust.WalAbs) [Persistent (NR w')] (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (hgn : gnAtB g γf) (S : backend.Data → Nat → Prop)
    (hS : ∀ Dl j, ¬ S Dl j → j ≤ uint.nat (metaIdx Dl)) (x : Option w64) (p : Option (Ino × NamesH)) (u : Nat)
    (r : GName × Ino × Option Nat × GName) (logged : Bool) (owner : Option GName) (hren : d.ren = none) (pw : Prop)
    (hSp : ∀ Dl j, ¬ S Dl j → j = 0 ∨ pw)
    -- (I-S; WAL lead 89, agy-1 #92 7683710385) a linear frame the removal refutation may use (`runB_crash`'s `F0`)
    (F : IProp GF) (defrag : Bool := false) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      rmCrashLaw WLb NR w' -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.running x p u r logged owner) defrag -∗ recRowB g.γrc γf WLb d -∗
      takeRowB g γf WLb x -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(□ (∀ (γc : GName) (k : w64) (Dl Dn : backend.Data), ⌜d.snaps !! uint.nat k ≠ none⌝ -∗
          ⌜S Dl (uint.nat k)⌝ -∗ iprop(floorRowB γf γc ∗ F) -∗ kbStageB c γc g.γb d.prov Dl Dn -∗ rmLiveB γf WLb k -∗
          False))) -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗ F -∗
      |={⊤}=> ∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (MOk (P := skelP) C (dataAOf d) A →
            MOk (P := skelP) C' (dataAOf (daCur { d with snaps := snapsKeep (S Dl) d.snaps } Dl Dn)) (A ++ A2)) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf (daCur { d with snaps := snapsKeep (S Dl) d.snaps } Dl Dn))
            (dataAOf (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D')) ∧ (D' = Dl ∨ D' = Dn)⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn g.γb 1)) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          floorRet γf (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D') pw) ∗
        RestDBRP c img eqD (noRecord w') (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D').prov
          (rmLawWN NR w' (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D')) L'
          (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D') ∗ F := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #HrmF #Hc0 #Hcr #Hgd #Hh Hb Hrow Htr #Hnr #HSD Hin Hic #Hpw HFr
  iunfold rmCrashLaw at HrmF
  imod bornRun_revive c img eqD L γf g WLb o d w' x p u r logged owner hren defrag $$ Hgd Hh Hb with HF
  iunfold bornRunF at HF
  icases HF with ⟨⟨%γc, %ko, %hko, Hfr, Hrun⟩, #Hlb⟩
  icases dataRunB_saved c img eqD (noRecord w') d.prov L d (kbStageB c γc g.γb d.prov) (rmTB γf WLb) ko $$ Hrun
    with ⟨Hrun, %hpr⟩
  -- (ledgers d5730d0312c, "the live install's lend") the removal facts weakened to the live law through the
  -- taken-index row, away from the install in flight, whose image the lend record revives
  imod runB_crash Q L L' V' c img eqD (noRecord w') d.prov d R (kbStageB c γc g.γb d.prov) (rmTB γf WLb)
    (rmLiveB γf WLb) ko S iprop(floorRowB γf γc ∗ F) hfs hdf hQ $$ Himg Hdet Hcr [Htr] [] [Hfr HFr] Hrun Hin Hic
    with ⟨%Dl, %Dn, %D', %hD', HK, ⟨Hfr, HFr⟩, HR⟩
  · iapply takeRowB_rmW g γf WLb x ko hgn hko $$ Htr
  · iintro !> %k %Dl %Dn %h1 %h2 Hf HK Hrm
    iapply Hnr $$ %γc %k %Dl %Dn %h1 %h2 Hf HK Hrm
  · iframe Hfr HFr
  icases kbStageB_pre c γc g.γb d.prov Dl Dn $$ HK with ⟨HK, #Hpre⟩
  icases kbStageB_crash c γf γc g.γb d.prov Dl Dn w' $$ HK Hfr Hgd with ⟨HK, Hfl⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, #HcN, #Hcn⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  ihave %h0all := floor_lb_all γf f d $$ Ha Hlb
  have hcmp : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C1 -∗ ⌜C <+: C1 ∨ C1 <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C1
  ihave %hc := hcmp $$ Hc0 Hc1
  icases born_records L c.γsd g.γrc γf WLb d A2 SD f hrc hSD $$ HSD Ha Hrow with ⟨Ha, Hrow, %h2⟩
  -- the committed bound: the longer of the slice's and the payload's
  obtain ⟨C', hCe, hC', hIl, hIn⟩ : ∃ C', (C' = C1 ∨ C' = C) ∧ C <+: C' ∧
      Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn) := by
    rcases hc with h | h
    · exact ⟨C1, .inl rfl, h, hI.1, hI.2.1⟩
    · exact ⟨C, .inr rfl, List.prefix_refl C, Skel.Model.Img_prefix h hI.1, Skel.Model.Img_prefix h hI.2.1⟩
  have hmok : MOk (P := skelP) C (dataAOf d) A →
      MOk (P := skelP) C' (dataAOf (daCur { d with snaps := snapsKeep (S Dl) d.snaps } Dl Dn)) (A ++ A2) := by
    intro hM
    obtain ⟨D0, hdb⟩ : ∃ D0, d.db = some D0 := by
      have := hM.2.2.1
      cases h : d.db with
      | none => simp [h] at this
      | some D0 => exact ⟨D0, rfl⟩
    have h0 := h0all D0 hdb
    exact MOk_bornKeepK d (hS Dl) hM hf.1 (by simp [hpr.2]) hdb hC' hIl hIn (by omega) hI.2.2 h2
  have hac := dataAbsCrash_keep { d with snaps := snapsKeep (S Dl) d.snaps } hD'
  have hfD' : f ≤ uint.nat (metaIdx D') := by rcases hD' with rfl | rfl <;> omega
  icases restDBRP_rm_monoNat c img eqD (noRecord w') d.prov (rmLiveB γf WLb) γf f L'
      { d with db := some D', snaps := snapsKeep (S Dl) d.snaps } $$ [] Ha HR with ⟨Ha, HR⟩
  · iintro !> %k Hrm
    iapply rmLiveB_lb γf WLb k $$ Hrm
  ihave #HL : □ (∀ k, (rmLiveB γf WLb k ∗ ⌜uint.nat k ≤ f⌝) -∗
      rmLawWN NR w' (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D') k) $$ []
  · iintro !> %k ⟨Hrm, %hle⟩
    iapply HrmF $$ %f %(daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D')
      %(fun D1 hD1 => by simp [daRest] at hD1; subst hD1; exact hfD') %k
    iapply rmLiveB_to_liveF γf WLb f k
    isplitl [Hrm]; · iexact Hrm
    ipureintro; exact hle
  ihave #HC' : skelClb c.γ.cl C' $$ []
  · rcases hCe with rfl | rfl
    · iexact Hc1
    · iexact Hc0
  -- (I-S; WAL lead 36) the floor retired beside the data the crash leaves: its indices at most `D'`'s, the kept
  -- images held, a dropped one at most `Dl`'s index (at most `D'`'s)
  have hlDn : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn) := hI.2.2
  imod floorRet_freezeNz ⊤ γf g.γrc WLb f d (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D') pw hrc
      (fun j hj => .inr ⟨D', by simp [daRest], by omega⟩)
      (fun j hj => by
        by_cases hSj : S Dl j
        · have h' : (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D').snaps !! j ≠ none := by
            show snapsKeep (S Dl) d.snaps !! j ≠ none
            rw [snapsKeep_lookup, if_pos hSj]; exact hj
          exact ⟨.inr (.inr h'), fun _ => .inr h'⟩
        · have := hS Dl j hSj
          refine ⟨.inr (.inl ⟨D', by simp [daRest], ?_⟩), fun hn => .inl ((hSp Dl j hSj).resolve_right hn)⟩
          rcases hD' with rfl | rfl <;> omega) $$ [Ha Hrow] with #HFR
  · iframe Ha Hrow Hpw Hnz
  imodintro
  iexists Dl, Dn, D', C'
  iframe HC' Hpre HFR
  isplitr; · ipureintro; exact ⟨hC', hmok, hac, hD'⟩
  isplitr [HFr]
  rotate_left
  · iexact HFr
  iapply restDBRP_reprov c img eqD (noRecord w') d.prov _ _ _ L' { d with db := some D', snaps := snapsKeep (S Dl) d.snaps } _
    ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2], by simp [daRest], by simp [daRest]⟩ $$ HR HL
  iintro %D %hD -
  have eD : D = D' := by simp at hD; exact hD.symm
  subst D
  iapply dbCertP_gen G L L' c.γ (noRecord w') (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D').prov D'
  iapply dbCertP_daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl Dn D' hD' c.γ (noRecord w')
  iframe HcL HcN Hcn

theorem bornRun_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) {o : Nat} (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (hgn : gnAtB g γf) (S : backend.Data → Nat → Prop)
    (hS : ∀ Dl j, ¬ S Dl j → j ≤ uint.nat (metaIdx Dl)) (x : Option w64) (p : Option (Ino × NamesH)) (u : Nat)
    (r : GName × Ino × Option Nat × GName) (logged : Bool) (owner : Option GName) (hren : d.ren = none) (pw : Prop)
    (hSp : ∀ Dl j, ¬ S Dl j → j = 0 ∨ pw) (defrag : Bool := false) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.running x p u r logged owner) defrag -∗ recRowB g.γrc γf WLb d -∗
      takeRowB g γf WLb x -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
        iprop(□ (∀ (γc : GName) (k : w64) (Dl Dn : backend.Data), ⌜d.snaps !! uint.nat k ≠ none⌝ -∗
          ⌜S Dl (uint.nat k)⌝ -∗ floorRowB γf γc -∗ kbStageB c γc g.γb d.prov Dl Dn -∗ rmLiveB γf WLb k -∗ False))) -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=> ∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (MOk (P := skelP) C (dataAOf d) A →
            MOk (P := skelP) C' (dataAOf (daCur { d with snaps := snapsKeep (S Dl) d.snaps } Dl Dn)) (A ++ A2)) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf (daCur { d with snaps := snapsKeep (S Dl) d.snaps } Dl Dn))
            (dataAOf (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D')) ∧ (D' = Dl ∨ D' = Dn)⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn g.γb 1)) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          floorRet γf (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D') pw) ∗
        RestDBRP c img eqD (noRecord w') (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D').prov
          (rmLawW w' (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D')) L'
          (daRest { d with snaps := snapsKeep (S Dl) d.snaps } Dl D') := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #Hwlw #Hc0 #Hcr #Hgd #Hh Hb Hrow Htr #Hnr #HSD Hin Hic #Hpw
  ihave #HrcL := rmCrashLaw_of_wlb WLb hcG $$ Hwlw
  imod bornRun_crashN Q L L' V' c img eqD γf g WLb (fun _ => iprop(False)) w' d R C A A2 SD hfs hdf hQ hSD hrc hgn S hS x p u r logged owner hren pw hSp
    iprop(True) defrag $$ Himg Hdet HrcL Hc0 Hcr Hgd Hh Hb Hrow Htr [] HSD Hin Hic Hpw [] with ⟨%Dl, %Dn, %D', %C', HC', Hp, Hpre, HFR, HR, -⟩
  · iintro !> %γc %k %Dl %Dn %h1 %h2 ⟨Hf, -⟩ HK Hrm
    iapply Hnr $$ %γc %k %Dl %Dn %h1 %h2 Hf HK Hrm
  · ipureintro; trivial
  imodintro
  iexists Dl, Dn, D', C'
  iframe HC' Hp Hpre HFR
  iexact HR


/-! ## `RestDB` with its `db` file's resource generic (the `ropen` arm) -/

/-- **`RestDB`'s rows with the `db` file's resource `X i` and the removal facts `Rm` generic** (for the `ropen` arm,
whose file is lent to the open's record): `RestDBR … Rm` is the instance `X i := fileHoldsMDurCI i D ∗ dbCertS r D` at
`d.db = some D` (`restDB_ofX`). (I-F; ledger "The born store's `ropen` arm", Data/K1 lead 44) The `db` entry is the
file `oi` (`none`: no file), its claim at the fraction `q` (the `ropen` arm's half; the whole after a crash), settled
when `st` (which also gives the recovered member level at all cuts), and across a crash keeping the entries below the commit bound `nl` the file or, when `lose`, gone
(`dbPendB`; the open's create is pending until `syncBackendDir`). -/
def RestDBX (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d : DA) (q : DFrac) (lose st : Prop)
    (Rm : w64 → IProp GF) (oi : Option Ino) (X : Ino → IProp GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js : Ino) (hd hm hs : NamesH) (M : GMap w64 backend.Data) (E : GMap w64 Unit) (nl : Nat),
      ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧ (st → namesSettled js hs ∧ lvlOwnP jm hm go!"snap" true) ∧
        dbPendB js hs nl oi lose ∧
        hs.cur !! go!"db" = oi.map .file ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D')⌝ ∗
      linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) q hs ∗ commitLbOr L nl ∗ orow oi X iprop(emp) ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) Rm M E ∗
      dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- `RestDBX` along maps of its removal facts and its file's resource, at a state with the same `pend`, `ren`, `snaps`
(it reads nothing else of the state). -/
theorem restDBX_mono (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d1 d2 : DA) (Rm1 Rm2 : w64 → IProp GF)
    (X1 X2 : Ino → IProp GF) (q : DFrac) (lose st : Prop) (oi : Option Ino)
    (h : d2.pend = d1.pend ∧ d2.ren = d1.ren ∧ d2.snaps = d1.snaps) :
    ⊢ RestDBX c img eqD L d1 q lose st Rm1 oi X1 -∗ □ (∀ k, Rm1 k -∗ Rm2 k) -∗ (∀ i, X1 i -∗ X2 i) -∗
      RestDBX c img eqD L d2 q lose st Rm2 oi X2 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨ep, er, esn⟩ := h
  iintro H #Hrm Hx
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl, %hf, #Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hnl, Hf, Hraw, Hroot⟩, Hid⟩
  ihave Hf : orow oi X2 iprop(emp) $$ [Hx Hf]
  · rcases oi with _ | i
    · isimp only [orow_none] at Hf; isimp only [orow_none]; iexact Hf
    · isimp only [orow_some] at Hf; isimp only [orow_some]; iapply Hx $$ Hf
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) Rm1 Rm2 M E $$ Hrm Hraw
  iunfold RestDBX
  iframe Hid
  isplitr; · ipureintro; rw [ep, er]; exact hpr
  iexists R, jd, jm, js, hd, hm, hs, M, E, nl
  iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hf Hraw Hroot
  ipureintro
  obtain ⟨a1, a2, a4, a5, a7, a8⟩ := hf
  refine ⟨a1, a2, a4, a5, a7, ?_⟩
  rw [esn]; exact a8

/-- (I-S, D64) **Extract `uint.nat k ≤ f` into `RestDBX`'s `rmLiveB` removal row and converse snaps row** without
consuming `monoNatAuthOwn γf 1 f`. -/
theorem restDBX_rm_monoNat (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d : DA)
    (γf : GName) (WLb : Nat → IProp GF) (f : Nat) (X : Ino → IProp GF) (q : DFrac) (lose st : Prop)
    (oi : Option Ino) :
    ⊢ monoNatAuthOwn (GF := GF) γf 1 f -∗ RestDBX c img eqD L d q lose st (rmLiveB γf WLb) oi X -∗
      monoNatAuthOwn (GF := GF) γf 1 f ∗ RestDBX c img eqD L d q lose st (rmLiveF WLb f) oi X := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hauth H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl, %hf, #Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hnl, Hf, Hraw, Hroot⟩, Hid⟩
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
  iexists R, jd, jm, js, hd, hm, hs, M, E, nl
  iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hf Hraw Hroot
  ipureintro; exact hf

/-- A resource of `RestDBX`'s file that does not depend on the file comes out. -/
theorem restDBX_pull {T : Type} (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (d : DA) (Rm : w64 → IProp GF)
    (P : T → IProp GF) (W : T → Ino → IProp GF) (q : DFrac) (lose st : Prop) (i : Ino) :
    ⊢ RestDBX c img eqD L d q lose st Rm (some i) (fun i => iprop(∃ x, P x ∗ W x i)) -∗
      ∃ x, P x ∗ RestDBX c img eqD L d q lose st Rm (some i) (W x) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl, %hf, #Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hnl, Hf, Hraw, Hroot⟩, Hid⟩
  isimp only [orow_some] at Hf
  icases Hf with ⟨%x, HP, Hf⟩
  iexists x
  iframe HP
  iunfold RestDBX
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, hd, hm, hs, M, E, nl
  iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hraw Hroot
  isimp only [orow_some]
  iframe Hf
  ipureintro; exact hf

/-- **`RestDBR` from `RestDBX`** at the file of `d`'s data with its certificate. -/
theorem restDB_ofX (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA)
    (D : backend.Data) (hdb : d.db = some D) (lose : Prop) (i : Ino) :
    ⊢ RestDBX c img eqD L d (DFrac.own 1) lose True Rm (some i)
        (fun i => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(bbolt.fileHoldsMDurCI i D ∗ dbCertS c.γ r D)) -∗
      RestDBR c img eqD r Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl, %hf, #Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, -, Hf, Hraw, Hroot⟩, Hid⟩
  isimp only [orow_some] at Hf
  icases Hf with ⟨Hf, Hdc⟩
  iunfold RestDBR
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨hR, hd0, hst, -, hi, hsn⟩ := hf
  obtain ⟨hss, hm0⟩ := hst trivial
  exact ⟨hR, hd0.1, hm0.1, hss, fun K => ⟨hd0.2 K, hm0.2 K⟩, hdb, by simpa using hi, hsn⟩

/-- (Data/K1 P2) **`RestDBRP` from `RestDBX`** at the file of `d`'s data with its row at the guard `o`. -/
theorem restDBRP_ofX (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF)
    (d : DA) (D : backend.Data) (hdb : d.db = some D) (lose : Prop) (i : Ino) :
    ⊢ RestDBX c img eqD L d (DFrac.own 1) lose True Rm (some i)
        (fun i => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(bbolt.fileHoldsMDurCI i D ∗ dbCertP c.γ o r D)) -∗
      RestDBRP c img eqD o r Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl, %hf, #Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, -, Hf, Hraw, Hroot⟩, Hid⟩
  isimp only [orow_some] at Hf
  icases Hf with ⟨Hf, Hdc⟩
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hdc Hraw Hroot
  ipureintro
  obtain ⟨hR, hd0, hst, -, hi, hsn⟩ := hf
  obtain ⟨hss, hm0⟩ := hst trivial
  exact ⟨hR, hd0.1, hm0.1, hss, fun K => ⟨hd0.2 K, hm0.2 K⟩, hdb, by simpa using hi, hsn⟩

/-- (I-F; Data/K1 lead 44) **`RestDBwP` from `RestDBX` without a `db` file** (`restDBRP_P`'s proof at `d.db = none`):
what a crash that lost the open's pending create leaves. -/
theorem restDBX_none (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop)
    (hW : ∀ s, W s none) (lose : Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) (X : Ino → IProp GF)
    (hdb : d.db = none) :
    RestDBX c img eqD L d (DFrac.own 1) lose True Rm none X ⊢ RestDBwP c img eqD o W Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBX at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl, %hf, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, -, -, Hraw, Hroot⟩, #Hid⟩
  obtain ⟨hR, hd0, hst, -, hi, hsn1⟩ := hf
  iunfold dataRootU at Hroot
  icases Hroot with ⟨#Hos, #Hab, #Hsi, %jd', Hp, -⟩
  ihave ⟨%hj, Hp⟩ := osPathS_rootInoW L R c.dd (DFrac.own 1) jd' jd hR $$ Hp
  obtain ⟨rfl, hRok⟩ := hj
  iunfold RestDBwP
  isplitr; · ipureintro; exact hpr
  iframe Hid
  iexists R, jd', hd, some (jm, hm), some (js, hs), M, E
  isplitr
  · ipureintro; exact ⟨hR, fun h => by simp at h, fun _ => by simp, hsn1, probeAgree_none _ _ _ _⟩
  iframe
  icases touchLeft_kindK L hd $$ Htd with ⟨%htd, Htd⟩
  icases touchLeft_kindK L hm $$ Htm with ⟨%htm, Htm⟩
  rw [lvlRow_some]
  isplitl [Hcd Htd]
  · simp only [memberKq_some, linkKeep_none]
    iframe Hcd Htd H1 Hcpy; ipureintro; exact hd0
  isplitl [Hcm Htm]
  · rw [orow_some, lvlRow_some]; iframe Hcm Htm H2; simp only [linkCopy, linkKeep_none]; isplitr <;> iempintro
  isplitl [Hsc Hdbn Hraw]
  · rw [orow_some]
    iexists none, 0
    iframe H3 Hsc Hraw
    isplitr; · ipureintro; exact ⟨hW _, settledLb_of_settled (hst trivial).1 0⟩
    isplitr; · iunfold commitLbOr; ileft; ipureintro; rfl
    isplitl [Hdbn]; · iunfold rmWinRow; rw [orow_none]; iexact Hdbn
    iunfold dbRowP
    rw [hdb, orow_none]
    ipureintro; simpa using hi
  iapply dataRootW_of L c R hRok jd' hR (some (js, hs)) $$ Hos Hab Hsi [Hp]
  · iexists jd'; iframe Hp; ipureintro; exact hR
  rw [orow_some]; iexact H3

/-- **`RestDBX` crosses a crash** (`restDB_crash`'s proof with the file's crossing the caller's, `Hcb`). (Data/K1 lead
44) The file `i` is kept (`Hcb` crosses its resource) or, when `lose`, the crash lost its name (`dbPendB`: a pending
create below the commit bound): the resource is dropped and the claim after the crash has no `db`. -/
theorem restDBX_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (d : DA) (Rm : w64 → IProp GF) (X Y : Ino → IProp GF) (R : Roots) (q : DFrac) (lose st : Prop) (i : Ino)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBX c img eqD L d q lose st Rm (some i) X -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (∀ (i : Ino) (Dx : List Ino) (J : Ino), ⌜i ∉ Dx⌝ -∗ ⌜V'.now.entry J go!"db" = some (.file i)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx true V' -∗ X i ={⊤}=∗
        Y i ∗ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i :: Dx) true V') ={⊤}=∗
      ∃ oi : Option Ino, ⌜oi = some i ∨ (lose ∧ oi = none)⌝ ∗
        RestDBX c img eqD L' d (DFrac.own 1) lose True Rm oi Y := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro #Himg HR Hin Hic Hcb
  iunfold RestDBX at HR
  icases HR with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %hd, %hm, %hs, %M, %E, %nl,
    ⟨%hrd, %hown, -, %hpd, %hi, %hsn⟩, Hcpy, #Hsdm, #Hsm, #Hsp, Hcd, Htd, Hcm, Htm, -, Hdbn, #Hnl, Hf, Hraw,
    Hroot⟩, #Hid⟩
  isimp only [orow_some] at Hf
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
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb0
  ihave #Hlb : osCommitLb (L := atCtxD L) nl $$ []
  · iunfold commitLbOr at Hnl
    icases Hnl with (%h0 | #H)
    · subst h0; iexact Hlb0
    · iexact H
  obtain ⟨ssd, hn0⟩ := hown
  isimp only [linkCopy] at Hcpy
  icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1), ((js, NameSet.only [go!"db"], hs), q),
      ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_cons.2
    isplitr; · iexact Hlk
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ nl ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have eDb : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
    hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])
  -- the `db` entry left: the file, or (a pending create, when `lose`) none
  obtain ⟨oi, hoi, hdbV⟩ : ∃ oi : Option Ino, (oi = some i ∨ (lose ∧ oi = none)) ∧
      V'.now.entry js go!"db" = oi.map .file := by
    rcases hpd K (fun y e E hm hy => hK2 (js, NameSet.only [go!"db"], hs) (by simp) y e E hm hy) with h | ⟨hl, h⟩
    · exact ⟨some i, .inl rfl, eDb.trans h⟩
    · exact ⟨none, .inr ⟨hl, rfl⟩, eDb.trans h⟩
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  -- The discarded member link and both probes were read at the same cut.
  have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
    rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact h1m)
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact hfm.2.1
  have hnms : (∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
    ⟨namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))) (hn0 K),
     namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))) hfm.2.2⟩
  -- the rows at `L'`, the `db` file and the snapshot directory being this arm's
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      (X i) (orow oi Y iprop(emp))
      iprop(∃ M' : GMap w64 backend.Data, ⌜∀ k, M' !! k = snapCrash.keepM V' js E M k⌝ ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
          Rm M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp Hf [Hcb] [Hraw]
    with ⟨%D', HP, Hf', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iintro %Dx %hDx Hr Hf
    rcases hoi with rfl | ⟨-, rfl⟩
    · have hdbV' : V'.now.entry js go!"db" = some (.file i) := hdbV
      have hiD : i ∉ Dx := fun hm => hDx i hm _ hdbV'
      imod Hcb $$ %i %Dx %js %hiD %hdbV' Hr Hf with ⟨Hf, Hr⟩
      imodintro
      iexists [i]
      simp only [List.singleton_append]
      isimp only [orow_some]
      iframe Hf Hr
      ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdbV' (.inr (Robust.snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdbV' (.inr (by decide))⟩
      · exact ⟨fun k => hDx x h _, hDx x h _⟩
    · imodintro
      iexists []
      simp only [List.nil_append]
      isimp only [orow_none]
      iframe Hr
      ipureintro
      intro x hx
      exact ⟨fun k => hDx x hx _, hDx x hx _⟩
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
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  imodintro
  iexists oi
  isplitr; · ipureintro; exact hoi
  iunfold RestDBX
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), M', E, 0
  have hcur : (namesOf V' js (.only [go!"db"])).cur !! go!"db" = oi.map .file := by
    rw [memberCrash.namesOf_only_cur]; exact hdbV
  have hnames := dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2
  have hmem := probeSettled_namesOf V' hV2 jm _ ht2
  isplitr
  · ipureintro
    refine ⟨hrd, ⟨probeSettled_namesOf V' hV2 jd _ ht1, fun K => (hnames K).1⟩,
      fun _ => ⟨namesOf_nil_settled V' hV2 js _, hmem, fun K => (hnames K).2⟩,
      dbPendB_of_settled (namesOf_nil_settled V' hV2 js _) hcur 0 lose, hcur, ?_⟩
    intro j D'
    intro hj
    obtain ⟨k, D'', hk, hE, hMk, heq⟩ := hsn j D' hj
    exact ⟨k, D'', hk, hE, by rw [hM' k, keepM_of_E hE]; exact hMk, heq⟩
  ihave Hcpy' := linkCopy_of_spine L' jd go!"member" (some go!"snap")
    (jm, namesOf V' jm (.except [go!"snap"]))
    (fun g e K => by cases e; exact lvlFactK_of hmem (fun K b => (hnames K).2 b) K) $$ Hsdm'
  iframe Hcpy' Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hraw' Hroot
  iunfold commitLbOr; ileft; ipureintro; rfl

/-- **The open's record crosses a crash** (`bkKc_crash_current` at `bkRecAt`): its two later credits open it once, its
token closes it on the crashed side, and the file left (a crash record by `backend.dbCrash`, or `Close`'s durable
file) holds one of the payload's pair at the new generation. -/
theorem bkRec_crashF (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (i0 J : Ino) (D : backend.Data)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (P : BParams) (W Pk : BNames → IProp GF)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      bkRecAt (hG := ⟨G, atCtxD L⟩) i0 D KB IC Out gic gout γo (gqOf γo) P W Pk -∗ tokQ (GF := GF) γo -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ Dl Dn D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ KB Dl Dn ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hl1 Hl2 #Hcr Hrec Htok Hr
  iunfold tokQ at Htok
  icases Htok with ⟨Htok, Hq⟩
  imod (backend.bkRecAt_crash i0 D KB IC Out gic gout γo (gqOf γo) P W Pk) $$ [Hrec Htok Hq Hl1 Hl2] with ⟨-, Hbody⟩
  · iframe Hrec Htok Hq Hcr Hl1 Hl2
  icases Hbody with (⟨%γd, %Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γd i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists Dl', Dn', D'
    iframe HK Hf' Hr
    ipureintro; exact hD'
  · isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dl', Dn', Dn'
    iframe HK Hr
    isplitr; · ipureintro; exact .inr rfl
    iexact Hf'

/-- **The `ropen` arm crosses a crash** (D10 between the open and the handover; `dcur = daCur d Dl Dn`,
`d' = daRest d Dl D'`): the open's record leaves `D' ∈ {Dl, Dn}` (`bkRec_crashF`) and the directory crosses with it
(`restDBX_crash`); the committed bound, the new records and the certificates (at the WAL's guard) as in the `run`
arm. -/
theorem bornROpen_crashN (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF) {o : Nat}
    (w' : Robust.WalAbs) [Persistent (NR w')] (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (hlose : o ≠ 0 ∨ noRecord w') {js0 : Ino} {γo0 γc0 : GName} {odb : Option backend.Data}
    {owner : Option GName} (pw : Prop) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      rmCrashLaw WLb NR w' -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ropen js0 γo0 γc0 odb owner) -∗ recRowB g.γrc γf WLb d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=>
      (∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (MOk (P := skelP) C (dataAOf d) A → MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2)) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf (daCur d Dl Dn))
            (dataAOf (daRest d Dl D')) ∧ (D' = Dl ∨ D' = Dn) ∧
          Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn)⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn g.γb 1)) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf (daRest d Dl D') pw) ∗
        RestDBRP c img eqD (noRecord w') (daRest d Dl D').prov (rmLawWN NR w' (daRest d Dl D')) L' (daRest d Dl D')) ∨
      (⌜o = 0 ∧ noRecord w'⌝ ∗
        RestDBwN c img eqD NR w' L' { d with db := none, pend := none, ren := none, prov := none } ∗
        -- (I-S; WAL lead 88) the floor the lost open held, for the caller to retire
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop((∃ f, floorAuth γf f) ∗ recRowB g.γrc γf WLb d))) := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #HrcL #Hc0 #Hcr #Hgd #Hh Hb Hrow #HSD Hin Hic #Hpw
  ihave #HrmF := HrcL
  iunfold rmCrashLaw at HrmF
  imod bornROpen_revive c img eqD L γf g WLb o d $$ Hh Hb with HF
  iunfold bornROpenF at HF
  icases HF with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0, %hd, %hm, %hs, %D, %M, %E, %KB, %IC, %Out, %gic, %gout, %γo, %γc, %P, %W,
    %Pk, %nl, %hf, #Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hrec, HkbW, Htok, Hl1, Hl2, #Hlb, Hraw, Hfr, Hroot⟩, #Hid⟩
  obtain ⟨a1, a2, a4, hdb, a7, a8, -⟩ := hf
  -- the directory with the open's record in place of the file
  ihave HX : RestDBX c img eqD L d (DFrac.own (1 : Qp).half) (o = 0) False (rmLiveB γf WLb) (some i0)
      (fun i => iprop(⌜i = i0⌝ ∗
      bkRecAt (hG := ⟨G, atCtxD L⟩) i0 D KB IC Out gic gout γo (gqOf γo) P W Pk ∗
      (∀ Dl Dn, KB Dl Dn -∗ kbStageB c γc g.γb d.prov Dl Dn) ∗ tokQ (GF := GF) γo ∗
      £ 1 ∗ £ 1)) $$ [H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hrec HkbW Htok Hl1 Hl2 Hraw Hroot]
  · iunfold RestDBX
    iframe Hid
    isplitr; · ipureintro; exact hpr
    iexists R0, jd, jm, js, hd, hm, hs, M, E, nl
    iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hraw Hroot
    isplitr; · ipureintro; exact ⟨a1, a2, False.elim, a4, a7, a8⟩
    rw [orow_some]
    isplitr; · ipureintro; rfl
    isplitl [Hrec]; · iexact Hrec
    iframe HkbW Htok Hl1 Hl2
  imod restDBX_crash Q L L' V' c img eqD d (rmLiveB γf WLb) _
      (fun i => iprop(∃ x : backend.Data × backend.Data × backend.Data,
        (⌜x.2.2 = x.1 ∨ x.2.2 = x.2.1⌝ ∗ kbStageB c γc g.γb d.prov x.1 x.2.1) ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i x.2.2)) R (DFrac.own (1 : Qp).half) (o = 0) False i0 hfs hdf
      $$ Himg HX Hin Hic [] with ⟨%oi, %hoi, HX⟩
  · iintro %i %Dx %J %hiD %hent Hr ⟨%e, Hrec, HkbW, Htok, Hl1, Hl2⟩
    subst e
    imod bkRec_crashF Q L L' Dx true V' i J D KB IC Out gic gout γo P W Pk hQ nec hent hiD
      $$ Hl1 Hl2 Hcr Hrec Htok Hr with ⟨%Dl, %Dn, %D', %hD', HK, Hf, Hr⟩
    ihave HK := HkbW $$ %Dl %Dn HK
    imodintro
    iframe Hr
    iexists (Dl, Dn, D')
    iframe HK Hf
    ipureintro; exact hD'
  rcases hoi with rfl | ⟨hl0, rfl⟩
  rotate_left
  · -- the crash lost the open's pending create (only at the boot rest, beside a WAL without a record)
    have hw' : noRecord w' := hlose.resolve_left (fun h => h hl0)
    ihave #HL := rmCrashLaw_db_none γf WLb NR w' (d' := { d with db := none, pend := none, ren := none, prov := none }) rfl
      $$ HrcL
    ihave Hfr := floorCeilB_row γf γc (uint.nat (metaIdx D)) $$ Hfr
    iunfold floorRowB at Hfr
    icases Hfr with ⟨%f, Ha, -⟩
    imodintro
    iright
    isplitr; · ipureintro; exact ⟨hl0, hw'⟩
    isplitr [Ha Hrow]
    rotate_left
    · iframe Hrow; iexists f; iexact Ha
    iunfold RestDBwN
    iapply restDBX_none c img eqD (noRecord w') noWin (fun _ => rfl) (o = 0) _ L' _ _ rfl
    iapply restDBX_mono c img eqD L' d { d with db := none, pend := none, ren := none, prov := none } (rmLiveB γf WLb)
      _ _ _ (DFrac.own 1) (o = 0) True none ⟨by simp [hpr.1], by simp [hpr.2], rfl⟩ $$ HX HL
    iintro %i H; iexact H
  icases restDBX_pull c img eqD L' d (rmLiveB γf WLb) _ _ _ _ _ _ $$ HX with ⟨%x, ⟨%hD', HK⟩, HX⟩
  obtain ⟨Dl, Dn, D'⟩ := x
  simp only at hD'
  icases kbStageB_pre c γc g.γb d.prov Dl Dn $$ HK with ⟨HK, #Hpre⟩
  -- (I-S; codex-1 #92 7681996502, WAL lead 82) the opening receipt on the cap, against the payload's cap: `idx D ≤ idx Dl`
  ihave #Hl0 := Hlb $$ %D %hdb
  icases kbStageB_capLb L c γc g.γb d.prov Dl Dn _ $$ HK Hl0 with ⟨HK, %h0⟩
  ihave Hfr := floorCeilB_row γf γc (uint.nat (metaIdx D)) $$ Hfr
  icases kbStageB_crash c γf γc g.γb d.prov Dl Dn w' $$ HK Hfr Hgd with ⟨HK, Hfl⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, #HcN, #Hcn⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hfl⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  icases restDBX_rm_monoNat c img eqD L' d γf WLb f _ _ _ _ _ $$ Ha HX with ⟨Ha, HX⟩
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
    icases SDK_rec L c.γsd g.γrc γf WLb d f j hrc $$ Hj Ha Hrow with ⟨Ha, Hrow, %hs⟩
    ipureintro
    rcases hs with h | h
    · omega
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
  have hdb' : (daRest d Dl D').db = some D' := by simp [daRest]
  have hfD' : f ≤ uint.nat (metaIdx D') := by
    rcases hD' with rfl | rfl <;> omega
  -- (I-S; WAL lead 36) the floor retired beside the data the crash leaves (its images kept)
  imod floorRet_freezeNz ⊤ γf g.γrc WLb f d (daRest d Dl D') pw hrc
      (fun j hj => .inr ⟨D', hdb', by omega⟩)
      (fun j hj =>
        have h' : (daRest d Dl D').snaps !! j ≠ none := by simpa [daRest] using hj
        ⟨.inr (.inr h'), fun _ => .inr h'⟩) $$ [Ha Hrow] with #HFR
  · iframe Ha Hrow Hpw Hnz
  imodintro
  ileft
  iexists Dl, Dn, D', C'
  iframe HC' Hpre HFR
  isplitr; · ipureintro; exact ⟨hC', hmok, hac, hD', hIl, hIn⟩
  -- the file's certificate at the crash state's provenance
  ihave #Hc' : dbCertP (hG := ⟨G, atCtxD L'⟩) c.γ (noRecord w') (daRest d Dl D').prov D' $$ []
  · iapply dbCertP_gen G L L' c.γ (noRecord w') (daRest d Dl D').prov D'
    iapply dbCertP_daRest d Dl Dn D' hD' c.γ (noRecord w') $$ [$HcL $HcN $Hcn]
  iapply restDBRP_ofX c img eqD (noRecord w') _ (rmLawWN NR w' (daRest d Dl D')) L' (daRest d Dl D') D' hdb' _ _
  iapply restDBX_mono c img eqD L' d (daRest d Dl D') (rmLiveF WLb f) (rmLawWN NR w' (daRest d Dl D')) _ _ _ _ _ _
    ⟨by simp [daRest, hpr.1], by simp [daRest, hpr.2], by simp [daRest]⟩ $$ HX
  · iintro !> %k Hl; iapply HrmF $$ %f %(daRest d Dl D') %(fun D0 hD0 => by rw [hdb'] at hD0; cases hD0; exact hfD') %k Hl
  · iintro %i Hf
    isplitl [Hf]
    · iexact Hf
    · iexact Hc'

theorem bornROpen_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) {o : Nat} (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (hlose : o ≠ 0 ∨ noRecord w') {js0 : Ino} {γo0 γc0 : GName} {odb : Option backend.Data}
    {owner : Option GName} (pw : Prop) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ropen js0 γo0 γc0 odb owner) -∗ recRowB g.γrc γf WLb d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=>
      (∃ (Dl Dn D' : backend.Data) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (MOk (P := skelP) C (dataAOf d) A → MOk (P := skelP) C' (dataAOf (daCur d Dl Dn)) (A ++ A2)) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf (daCur d Dl Dn))
            (dataAOf (daRest d Dl D')) ∧ (D' = Dl ∨ D' = Dn) ∧
          Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn)⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn g.γb 1)) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf (daRest d Dl D') pw) ∗
        RestDBRP c img eqD (noRecord w') (daRest d Dl D').prov (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D')) ∨
      (⌜o = 0 ∧ noRecord w'⌝ ∗
        RestDBw c img eqD w' L' { d with db := none, pend := none, ren := none, prov := none } ∗
        -- (I-S; WAL lead 88) the floor the lost open held, for the caller to retire
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop((∃ f, floorAuth γf f) ∗ recRowB g.γrc γf WLb d))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hwlw #Hc0 #Hcr #Hgd #Hh Hb Hrow #HSD Hin Hic #Hpw
  ihave #HrcL := rmCrashLaw_of_wlb WLb hcG $$ Hwlw
  rw [← RestDBwN_false]
  iapply bornROpen_crashN Q L L' V' c img eqD γf g WLb (fun _ => iprop(False)) w' d R C A A2 SD hfs hdf hQ hSD hrc hlose pw
    $$ Himg HrcL Hc0 Hcr Hgd Hh Hb Hrow HSD Hin Hic Hpw

/-! ## The `ren j` arm -/

/-- **The `ren j` arm crosses a crash** (D1, `storage/backend.go:62-77`; `dcur = d`): the rename of `<j>.snap.db` onto
`db` is kept or lost whole (`bornRen_pairCrash`). Lost, `db` names the old file (`Dn`, at the provenance) and the
image's file is a file of the snapshot directory again (`snapDirRawM_crashK`, its index durably named): `d'` is `d`
without the rename. Kept, `db` names the image's file (`Ds`, at `some j`) and the snapshot directory loses it:
`d' = daRestRen d j Ds`. The removal row's live form becomes the law beside the crashed WAL `w'`. -/
theorem bornRen_crashN (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF) {o : Nat}
    (w' : Robust.WalAbs) (d : DA) (j : Nat) (R : Roots)
    (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (pw : Prop) (hjpw : d.ren = some j → 0 < j → pw) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      rmCrashLaw WLb NR w' -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ren j) -∗ recRowB g.γrc γf WLb d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=> ∃ d' : DA, ⌜MOk (P := skelP) C (dataAOf d) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d')⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf d' pw) ∗
        RestDBN c img eqD d'.prov NR w' L' d' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #HrmF #Hh Hb Hrow #HSD Hin Hic #Hpw
  iunfold rmCrashLaw at HrmF
  imod bornRen_revive c img eqD L γf g WLb o d j $$ Hh Hb with HF
  iunfold bornRenF at HF
  icases HF with ⟨%Dn, %Ds, %hds, ⟨%R0, %jd, %jm, %js, %i0, %is, %hd, %hm, %xr, %er, %M, %E, %Dl,
    ⟨%hrd, %hown, %hMj, %hrow⟩, Hcpy, #Hsdm, #Hsm, #Hsp, Hcd, Htd, Hcm, Htm, -, ⟨%dq, Hpath⟩, Hren,
    Hsrc, Hf0, Hfs, HKl, #Hcn, -, #Hcs, ⟨%k, %hk, #Hik⟩, Hraw, Hroot⟩, #Hid⟩
  obtain ⟨hp, hr, hdb, hsj, hle1, hle2⟩ := hds
  -- the new records, against the floor and the saved images (before the crash)
  iunfold kbCapB at HKl
  icases HKl with ⟨%γc, Hfr, HKl⟩
  iunfold kbStageB at HKl
  icases HKl with ⟨%nb, -, HKl, -, Hcap⟩
  iunfold dsKBP at HKl
  icases HKl with ⟨%Cl, -, %hIl, -⟩
  icases floorRowB_floor γf γc Dl Dn hIl.2.2 $$ Hfr Hcap with ⟨Hfl, -⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hfl⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  icases snapCrash.snapDirRawM_rm_monoNat R0 (config.snapDirOf c.dd) c.γsd γf f (img L) (rmLiveB γf WLb) M E
      $$ [] Ha Hraw with ⟨Ha, Hraw⟩
  · iintro !> %k' Hrm; iapply rmLiveB_lb γf WLb k' $$ Hrm
  ihave Hraw := snapCrash.snapDirRawM_monoRm R0 (config.snapDirOf c.dd) c.γsd (img L)
    (fun k' => iprop(rmLiveB γf WLb k' ∗ ⌜uint.nat k' ≤ f⌝)) (rmLiveF WLb f) M E $$ [] Hraw
  · iintro !> %k' ⟨Hrm, %hle⟩; iapply rmLiveB_to_liveF γf WLb f k'; iframe Hrm; ipureintro; exact hle
  ihave #HL : □ (∀ k', rmLiveF WLb f k' -∗ rmLawWN NR w' d k') $$ []
  · iintro !> %k' Hl; iapply HrmF $$ %f %d %(fun D0 hD0 => by rw [hdb] at hD0; cases hD0; exact hfl.2) %k' Hl
  icases born_records L c.γsd g.γrc γf WLb d A2 SD f hrc hSD $$ HSD Ha Hrow with ⟨Ha, Hrow, %h2⟩
  have hmok := MOk_bornRen d hM hp hr hdb hfl.2 (Nat.le_trans hfl.2 hle2) h2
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
  obtain ⟨ssd, hn0⟩ := hown
  isimp only [linkCopy] at Hcpy
  icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1),
      ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)] $$ [Hcd Hcm]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitr; · iexact Hlk
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  -- The discarded member link and both probes were read at the same cut.
  have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
    rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact h1m)
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact hfm.2.1
  have hnms : (∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
    ⟨namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))) (hn0 K),
     namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))) hfm.2.2⟩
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
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L') (rmLawWN NR w' d) M' E)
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
        (config.snapDirOf c.dd) c.γsd (img L) (img L') (rmLiveF WLb f) (rmLawWN NR w' d) M E ko hJ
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
  have hdbN : (namesOf V' js (.only [go!"db"])).cur !! go!"db" = some (.file idb) := by
    rw [memberCrash.namesOf_only_cur]; exact hdbV
  have hset := fun J (h : NameSet) => namesOf_nil_settled V' hV2 J h
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  rcases ko with _ | ⟨k2, D2⟩
  · -- kept: `db` names the image's file
    obtain ⟨e1, e2, e3⟩ := hko0 rfl
    subst is Ds r'
    -- (I-S; WAL lead 36) the floor retired beside the renamed image: the floor at most `Dn`'s index (at most the
    -- image's), the renamed index at most the image's (`MOk`'s received-image bound), the other images held
    have hjDf : j ≤ uint.nat (metaIdx Df) := hM.2.1 j (dataOf Df) (by simp [hsj])
    imod floorRet_freezeNz ⊤ γf g.γrc WLb f d (daRestRen d j Df) pw hrc
        (fun j' hj' => .inr ⟨Df, rfl, by have := hfl.2; omega⟩)
        (fun j' hj' => by
          by_cases hjj : j = j'
          · subst hjj
            exact ⟨.inr (.inl ⟨Df, rfl, hjDf⟩), fun hn =>
              .inl (Classical.byContradiction fun h0 => hn (hjpw hr (Nat.pos_of_ne_zero h0)))⟩
          · have h' : GMap.delete j d.snaps !! j' ≠ none := by rw [GMap.lookup_delete_ne _ hjj]; exact hj'
            exact ⟨.inr (.inr h'), fun _ => .inr h'⟩) $$ [Ha Hrow] with #HFR
    · iframe Ha Hrow Hpw Hnz
    imodintro
    iexists daRestRen d j Df
    iframe HFR
    isplitr; · ipureintro; exact ⟨hmok, dataAbsCrash_ren d hr hsj⟩
    iunfold RestDBN
    iunfold RestDBR
    isplitr; · ipureintro; simp [daRestRen]
    iframe Hid'
    iexists R0, jd, jm, js, idb, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
      namesOf V' js (.only [go!"db"]), Df, M', E
    ihave Hraw' := snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
      (rmLawWN NR w' d) (rmLawWN NR w' (daRestRen d j Df)) M' E $$ [] Hraw'
    · iintro !> %i Hi
      iapply (rmLawWN_mono NR w' d (daRestRen d j Df) (fun k hk D0 hD0 => by
        simp only [daRestRen, Option.some.injEq] at hD0
        subst hD0
        have := hk Dn hdb
        omega) i) $$ Hi
    have hp' : (daRestRen d j Df).prov = some j := rfl
    rw [hp']
    iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hcert' Hraw' Hroot
    ipureintro
    refine ⟨hrd, probeSettled_namesOf V' hV2 jd _ ht1, probeSettled_namesOf V' hV2 jm _ ht2, hset js _, dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, rfl, hdbN, ?_⟩
    intro j' D' hj'
    have hj'' := (GMap.lookup_delete_Some _ _ _ _).1 hj'
    obtain ⟨k'', D'', hk'', hE, hMk, heq⟩ := hrow j' D' (Ne.symm hj''.1) hj''.2
    refine ⟨k'', D'', hk'', hE, ?_, heq⟩
    rw [hM' k'', snapCrash.keepMK_ne (by rintro ⟨_, h⟩; cases h), keepM_of_E hE]; exact hMk
  · -- lost: `db` names the old file, and the image's file is back in the snapshot directory
    obtain ⟨hx, e1, e2, e3⟩ := hko1 _ rfl
    simp only [Prod.mk.injEq] at hx
    obtain ⟨ek, eD⟩ := hx
    subst k' Ds i0 Dn r'
    -- (I-S; WAL lead 36) the floor retired beside the data without the rename (its backend and images kept)
    imod floorRet_freezeNz ⊤ γf g.γrc WLb f d { d with ren := none } pw hrc
        (fun j' hj' => .inr ⟨_, hdb, by have := hfl.2; omega⟩)
        (fun j' hj' => ⟨.inr (.inr hj'), fun _ => .inr hj'⟩) $$ [Ha Hrow] with #HFR
    · iframe Ha Hrow Hpw Hnz
    imodintro
    ihave Hraw' := snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
      (rmLawWN NR w' d) (rmLawWN NR w' { d with ren := none }) M' E $$ [] Hraw'
    · iintro !> %i Hi
      iapply (rmLawWN_mono NR w' d { d with ren := none } (fun k hk => hk) i) $$ Hi
    iexists { d with ren := none }
    iframe HFR
    isplitr; · ipureintro; exact ⟨hmok, dataAbsCrash_renLost hp⟩
    iunfold RestDBN
    iunfold RestDBR
    isplitr; · ipureintro; exact ⟨hp, rfl⟩
    iframe Hid'
    iexists R0, jd, jm, js, idb, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
      namesOf V' js (.only [go!"db"]), Df, M', E
    iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hcert' Hraw' Hroot
    ipureintro
    refine ⟨hrd, probeSettled_namesOf V' hV2 jd _ ht1, probeSettled_namesOf V' hV2 jm _ ht2, hset js _, dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, hdb, hdbN, ?_⟩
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

theorem bornRen_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) {o : Nat} (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (d : DA) (j : Nat) (R : Roots)
    (C : List LogEntry) (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hM : MOk (P := skelP) C (dataAOf d) A)
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hrc : rcAtF γf g.γrc) (pw : Prop) (hjpw : d.ren = some j → 0 < j → pw) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ren j) -∗ recRowB g.γrc γf WLb d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorPw γf pw) -∗
      |={⊤}=> ∃ d' : DA, ⌜MOk (P := skelP) C (dataAOf d) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf d) (dataAOf d')⌝ ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf d' pw) ∗
        RestDB c img eqD d'.prov w' L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #Hwlw #Hh Hb Hrow #HSD Hin Hic #Hpw
  ihave #HrcL := rmCrashLaw_of_wlb WLb hcG $$ Hwlw
  simp only [← RestDBN_false]
  iapply bornRen_crashN Q L L' V' c img eqD γf g WLb (fun _ => iprop(False)) w' d j R C A A2 SD hfs hdf hM hSD hrc pw hjpw
    $$ Himg Hdet HrcL Hh Hb Hrow HSD Hin Hic Hpw

section liveRename
set_option maxHeartbeats 4000000

/-- I-S, I-F. Crash the running commit, both rename claims, and the
snapshot directory together. A missing taken image is excused only
when it became the new database. Every other removal still has its
original live receipt. -/
theorem bornRunRen_directory (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dc : List Ino)
    (V' : Hist) (c : DataNU) (R : Roots) (k : w64) (js i0 is : Ino) (xr : Nat) (er : Fs.LogEntry)
    (img : w64 → backend.Data → IProp GF) (Ds : backend.Data) (dq : DFrac)
    (KB : backend.Data → backend.Data → IProp GF) (γt : GName)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (d : DA) (u : Nat) (hu : u < uint.nat k) (hr : d.ren = some (uint.nat k))
    (hs : d.snaps.lookup (uint.nat k) = some Ds)
    (Js : List Ino) (jd jm : Ino) (img' : w64 → backend.Data → IProp GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (hg : gnAtB g γf)
    (hrd : (c.dd, jd) ∈ R)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf R V'.now)
    (hjm : V'.now.entry jd go!"member" = some (.dir jm))
    (htd : touchP (V'.now.entry jd)) (htm : touchP (V'.now.entry jm))
    (hJs : ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ Dc, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let d0 := fun Dl : backend.Data =>
      { d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps };
    ⊢ osSharedInv (L := atCtxD L) R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dc true V' -∗
      bornRenSrc c L (uint.nat k) js is xr er -∗ Robust.dataRenName js i0 is xr er -∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) dq js -∗ □ img k Ds -∗
      bbolt.fileHoldsMDurC is Ds -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      runCrashB L i0 KB γt -∗ token γt -∗
      osSharedInv (L := atCtxD L') R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      Robust.dataSnapOwnJ L' (c.toN R) -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      £ 1 -∗ snapDirKeepR (config.snapDirOf c.dd) c.γsd img (rmTB γf WLb) -∗
      takeRowB g γf WLb (some k) -∗ □ (∀ i D, img i D -∗ img' i D) ={⊤}=∗
      ∃ (Dr : List Ino) (Dl Dn : backend.Data) (ko : Option (w64 × backend.Data)) (idb : Ino)
          (D' : backend.Data) (d' : DA) (M : GMap w64 backend.Data) (E : GMap w64 Unit),
        KB Dl Dn ∗ ⌜V'.now.entry js go!"db" = some (.file idb)⌝ ∗
        ⌜Skel.Model.dataAbsCrash skelP (dataAOf (daCur (d0 Dl) Dl Dn)) (dataAOf d') ∧
          d'.db = some D' ∧
          ((ko = some (k, Ds) ∧ idb = i0 ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest (d0 Dl) Dl D') ∨
           (ko = none ∧ idb = is ∧ D' = Ds ∧ d' = daRestRen (d0 Dl) (uint.nat k) Ds))⌝ ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) idb D' ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R (config.snapDirOf c.dd) c.γsd img'
          (fun i => iprop(rmLiveB γf WLb i ∨ ⌜ko = none ∧ i = k⌝)) M E ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [go!"snap"] js ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member"] jm ∗
        osNames (L := atCtxD L') jd (.except [go!"member"]) (DFrac.own 1) (namesOf V' jd (.except [go!"member"])) ∗
        touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jd (.except [go!"member"])) ∗
        osNames (L := atCtxD L') jm (.except [go!"snap"]) (DFrac.own 1) (namesOf V' jm (.except [go!"snap"])) ∗
        touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jm (.except [go!"snap"])) ∗
        Robust.dataSnapCall L' (c.toN R) ∗
        osNames (L := atCtxD L') js (.only [go!"db"]) (DFrac.own 1) (namesOf V' js (.only [go!"db"])) ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (Dr ++ Dc) true V' := by
  classical
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro d0
  iintro #Hsi Hr Hsrc Hdb Hp #Hi Hs Hlc #Hcr Hci Htk #Hsi' HJs Hown #Hsp Hlc2 Hkeep Htr #Himg
  imod bornRunRen_crash Q L L' Dc V' c R k js i0 is xr er img Ds dq KB γt hQ nec d u hu hr hs $$ Hsi Hr Hsrc Hdb Hp Hi Hs Hlc Hcr Hci Htk
      with ⟨Hr, %Dl, %Dn, %ko, %idb, HK, %hdbV, Hkit, Hfile⟩
  let rem := fun i : w64 => iprop(rmLiveB (GF := GF) γf WLb i ∨ ⌜snapCrash.kidx ko ≠ some k ∧ i = k⌝)
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R) jd jm js
      iprop(emp)
      iprop(∃ (D' : backend.Data) (d' : DA),
            ⌜Skel.Model.dataAbsCrash skelP (dataAOf (daCur (d0 Dl) Dl Dn)) (dataAOf d') ∧
              d'.db = some D' ∧
              ((ko = some (k, Ds) ∧ idb = i0 ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest (d0 Dl) Dl D') ∨
               (ko = none ∧ idb = is ∧ D' = Ds ∧ d' = daRestRen (d0 Dl) (uint.nat k) Ds))⌝ ∗
            bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) idb D')
      iprop(∃ (M : GMap w64 backend.Data) (E : GMap w64 Unit),
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R (config.snapDirOf c.dd) c.γsd img' rem M E)
      hrd hfs hV2 hw hjm htd htm hJs hsd hfit hD
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp [] [Hfile] [Hlc2 Hkeep Htr Hkit]
    with ⟨%Dr, ⟨%M, %E, Hraw⟩, ⟨%D', %d', %hres, Hf⟩, #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iempintro
  · iintro %Dx %hDx Hr -
    have hiD : idb ∉ Dx := fun hm => hDx idb hm _ hdbV
    imod Hfile $$ %Dx %hiD Hr with ⟨%D2, %d2, %hD2, Hf, Hr⟩
    imodintro
    iexists [idb]
    simp only [List.singleton_append]
    iframe Hr
    isplitr
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun i => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db i).symm),
          file_ne_of_ne hw hdbV (.inr (by decide))⟩
      · exact ⟨fun i => hDx x h _, hDx x h _⟩
    iexists D2, d2
    iframe Hf
    ipureintro; exact hD2
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    ihave Hkeep := snapCrash.keepInput_keepR (atCtxD L) _ _ _ _ $$ Hkeep
    imod snapCrash.snapDir_crashRawMK (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R js
        (config.snapDirOf c.dd) c.γsd img img' (rmTB γf WLb) rem ko hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hlc2 Hkeep Hcr [Htr] Himg Hk Hsi Hr Hdo Hslots Hkit with ⟨%D4, %M0, %M, %E, -, Hraw, Hr⟩
    · iintro %S #HS
      ihave #Haway := takeRowB_rmW g γf WLb (some k) (some (k, Ds)) hg rfl $$ Htr %S HS
      iintro !> %i %hi
      by_cases he : i = k
      · subst i; iright; ipureintro; exact ⟨hi.2, rfl⟩
      ileft
      iapply Haway $$ %i
      ipureintro
      exact ⟨hi.1, fun h => he (Option.some.inj h).symm⟩
    imodintro
    iexists D4
    iframe Hr
    iexists M, E
    iexact Hraw
  imodintro
  iexists Dr, Dl, Dn, ko, idb, D', d', M, E
  iframe HK Hf Hsp' Hsm' Hsdm' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hr
  isplitr; · ipureintro; exact hdbV
  isplitr; · ipureintro; exact hres
  iapply snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R (config.snapDirOf c.dd) c.γsd img' rem _ M E $$ [] Hraw
  iintro !> %i H
  icases H with (H | ⟨%hne, %he⟩)
  · ileft; iexact H
  iright; ipureintro
  rcases hres.2.2 with h | h
  · exact absurd (by rw [h.1]; rfl) hne
  exact ⟨h.1, he⟩

/-- I-S, I-W. Resolve the directory's one possible exception using the
first WAL notification and the installed file's index. Recovered held
images must be present, including the one restored on a lost rename.
Read the old floor without advancing it. -/
theorem bornRunRen_rest (L : GooseLocalGS GF) (R : Roots) (c : DataNU) (γf : GName)
    (WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF) (w' : Robust.WalAbs)
    [Persistent (NR w')]
    (img : w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) (d d' : DA) (Dl Dn D' Ds : backend.Data)
    (k : w64) (ko : Option (w64 × backend.Data)) (u f : Nat)
    (hfu : f ≤ u) (hfl : f ≤ uint.nat (metaIdx Dl))
    (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)) (hu : u < uint.nat k)
    (hi : uint.nat (metaIdx Ds) = uint.nat k)
    (hout : let d0 := {d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps};
            (ko = some (k, Ds) ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest d0 Dl D') ∨
            (ko = none ∧ d' = daRestRen d0 (uint.nat k) Ds)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ WLb (uint.nat k) -∗
      rmCrashLaw WLb NR w' -∗
      □ (∀ (j : Nat) (D : backend.Data), ⌜d.snaps !! j = some D⌝ →
          ∃ (i : w64) (V : backend.Data), ⌜uint.nat i = j ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗
            snapSaved c.γsd i ∗ □ img i V) -∗
      □ (∀ (i : w64) (D1 D2 : backend.Data), img i D1 -∗ img i D2 -∗ ⌜eqD D1 D2⌝) -∗
      monoNatAuthOwn γf 1 f -∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd img
        (fun i => iprop(rmLiveB γf WLb i ∨ ⌜ko = none ∧ i = k⌝)) M E -∗
      monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd img (rmLawWN NR w' d') M E ∗
      ⌜∀ (j : Nat) (D : backend.Data), d'.snaps !! j = some D →
        ∃ (i : w64) (V : backend.Data), uint.nat i = j ∧ E !! i ≠ none ∧ M !! i = some V ∧ eqD V D⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsub : ∀ j D, d'.snaps !! j = some D →
      f < j ∧ d.snaps !! j = some D ∧ (ko = none → j ≠ uint.nat k) := by
    intro j D hj
    rcases hout with ⟨hko, -, rfl⟩ | ⟨-, rfl⟩
    · simp only [daRest] at hj
      obtain ⟨hp, ho⟩ := snapsKeep_some hj
      exact ⟨by omega, ho, fun h => by simp [hko] at h⟩
    · simp only [daRestRen] at hj
      obtain ⟨hne, hkeep⟩ := (GMap.lookup_delete_Some _ _ _ _).1 hj
      obtain ⟨hp, ho⟩ := snapsKeep_some hkeep
      exact ⟨by omega, ho, fun _ => by omega⟩
  have hdb : ∀ D, d'.db = some D →
      f ≤ uint.nat (metaIdx D) ∧ (ko = none → uint.nat k ≤ uint.nat (metaIdx D)) := by
    intro D hD
    rcases hout with ⟨hko, h, rfl⟩ | ⟨-, rfl⟩
    · simp only [daRest, Option.some.injEq] at hD
      subst D
      refine ⟨?_, fun h => by simp [hko] at h⟩
      rcases h with rfl | rfl <;> omega
    · simp only [daRestRen, Option.some.injEq] at hD
      subst D; exact ⟨by omega, fun _ => by omega⟩
  let rem := fun i : w64 => iprop(rmLiveB (GF := GF) γf WLb i ∨ ⌜ko = none ∧ i = k⌝)
  iintro #Hk #HrmF #Hsv #Hdet Ha Hraw
  iunfold rmCrashLaw at HrmF
  icases snapCrash.snapDirRawM_savedAll_dom R (config.snapDirOf c.dd) c.γsd img rem M E
      (monoNatAuthOwn γf 1 f) (fun j => d'.snaps !! j) eqD $$ [] Hdet [] Ha Hraw
      with ⟨Hraw, Ha, %hdom⟩
  · iintro !> %j %D %hj
    iapply Hsv $$ %j %D %((hsub j D hj).2.1)
  · iintro !> %i %hi' Ha Hrm
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.mp hi'
    obtain ⟨hlt, -, hne⟩ := hsub _ D hD
    icases Hrm with (Hrm | ⟨%hko, %he⟩)
    · ihave %hle := rmLiveB_floor γf WLb f i $$ Ha Hrm
      omega
    exact absurd (congrArg uint.nat he) (hne hko)
  icases snapCrash.snapDirRawM_monoRmF R (config.snapDirOf c.dd) c.γsd img rem (rmLawWN NR w' d') M E
      (monoNatAuthOwn γf 1 f) $$ [] Ha Hraw with ⟨Ha, Hraw⟩
  · iintro !> %i Ha Hrm
    icases Hrm with (Hrm | ⟨%hko, %he⟩)
    · ihave %hle := rmLiveB_floor γf WLb f i $$ Ha Hrm
      iframe Ha
      iapply HrmF $$ %f %d' %(fun D hD => (hdb D hD).1) %i
      iapply rmLiveB_to_liveF γf WLb f i $$ [$Hrm]
      ipureintro; exact hle
    subst i
    iframe Ha
    iapply HrmF $$ %(uint.nat k) %d' %(fun D hD => (hdb D hD).2 hko) %k
    iunfold rmLiveF
    have hpos : rmAt k = uint.nat k := by unfold rmAt; omega
    rw [hpos]
    iframe Hk; ipureintro; exact Nat.le_refl _
  iframe Ha Hraw
  ipureintro; exact hdom

/-- I-S, I-B, I-W. Recover the running store during a live install. Both
the provenance and the restored snapshots follow the physical rename.
Return the original floor and receipt authority for retirement. -/
theorem bornRunRen_recover (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    (V' : Hist) (c : DataNU) (R R0 : Roots) (k : w64) (jd jm js i0 is : Ino)
    (hd hm : NamesH) (xr : Nat) (er : Fs.LogEntry) (Ds : backend.Data)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γt : GName)
    (d : DA) (u : Nat) (hu : u < uint.nat k) (hr : d.ren = some (uint.nat k))
    (hs : d.snaps.lookup (uint.nat k) = some Ds) (hi : uint.nat (metaIdx Ds) = uint.nat k)
    (γf γc : GName) (g : DataGB) (SD WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF) (hg : gnAtB g γf)
    (hrd : (c.dd, jd) ∈ R0) (hown : lvlOwnP jd hd go!"member" true)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (C : List LogEntry) (A A2 : List Nat) (w' : Robust.WalAbs) [Persistent (NR w')]
    (hM : MOk (P := skelP) C (dataAOf d) A) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (i : w64) (D1 D2 : backend.Data), img L' i D1 -∗ img L' i D2 -∗ ⌜eqD D1 D2⌝) -∗
      rmCrashLaw WLb NR w' -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) -∗ skelClb c.γ.cl C -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ □ WLb (uint.nat k) -∗
      floorCeilB γf γc u -∗ recRowB g.γrc γf WLb d -∗ takeRowB g γf WLb (some k) -∗
      □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) -∗
      □ (∀ (j : Nat) (D' : backend.Data), ⌜d.snaps !! j = some D'⌝ →
        ∃ (i : w64) (V : backend.Data), ⌜uint.nat i = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗
          snapSaved c.γsd i ∗ □ img L i V) -∗
      linkCopy L jd go!"member" (some go!"snap") (jm, hm) -∗
      osSpineDur jm [go!"snap"] js -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      osNames (L := atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd -∗
      osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm -∗
      bornRenSrc c L (uint.nat k) js is xr er -∗ Robust.dataRenName js i0 is xr er -∗
      osPathS (L := atCtxD L) R0 (config.snapDirOf c.dd) DFrac.discard js -∗ □ img L k Ds -∗
      dbCertS c.γ (some (uint.nat k)) Ds -∗ bbolt.fileHoldsMDurC is Ds -∗
      £ 1 -∗ runCrashB L i0 (kbStageB c γc g.γb d.prov) γt -∗ token γt -∗
      £ 1 -∗ snapDirKeepR (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      dataRootU c L R0 -∗ idPfxInv c.gen c.pfx -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry) (f : Nat), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d') ∧
          dcur.ren = d.ren ∧ dcur.prov = d.prov ∧
          ∃ D, d'.db = some D ∧ f ≤ uint.nat (metaIdx D) ∧
            ∀ j, d.snaps !! j ≠ none → j ≤ uint.nat (metaIdx D) ∨ d'.snaps !! j ≠ none⌝ ∗
        -- (I-S; WAL lead 89) the journaled rename's bound: the crashed WAL's evidence, or the non-return witness
        (⌜walSyncedIn (walOf w')⌝ ∨ NR w') ∗
        monoNatAuthOwn γf 1 f ∗ recRowB g.γrc γf WLb d ∗ RestDBwN c img eqD NR w' L' d' := by
  classical
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩

  iintro #Himg #Hdet #HrcL #Hgd #Hc0 #HSD #Hw Hfr Hrow Htr #Hlb0 #Hsv Hcpy #Hsm #Hsp Hcd Hcm
    Hsrc Hren Hpath #Hik #Hcs Hfs Hlc Hci Htk Hlc2 Hkeep Hroot #Hid Hin Hic #Hcr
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
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  obtain ⟨ssd, hn0⟩ := hown
  isimp only [linkCopy] at Hcpy
  icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own (1 : Qp).half),
      ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)] $$ [Hcd Hcm]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitr; · iexact Hlk
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  -- The discarded member link and both probes were read at the same cut.
  have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
    rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact h1m)
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact hfm.2.1
  have hnms : (∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
    ⟨namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))) (hn0 K),
     namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))) hfm.2.2⟩

  imod bornRunRen_directory Q L L' Dc V' c R0 k js i0 is xr er (img L) Ds DFrac.discard
      (kbStageB c γc g.γb d.prov) γt hQ nec d u hu hr hs Js jd jm (img L')
      γf g WLb hg hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
      $$ Hsi Hr Hsrc Hren Hpath Hik Hfs Hlc Hcr Hci Htk Hsi' HJs Hown Hsp Hlc2 Hkeep Htr Himg
      with ⟨%Dr, %Dl, %Dn, %ko, %idb, %D', %d', %M, %E, HK, %hdbV, ⟨%hac, %hdb', %hout⟩, Hf', Hraw,
        #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, -⟩
  -- Read the ceiling and cap at the same floor used to check old receipts.
  iunfold floorCeilB at Hfr
  icases Hfr with ⟨%f, Ha, #Hcap, %hfu⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  iunfold kbStageB at HK
  icases HK with ⟨%n, Hbit, HK, -, HcapA⟩
  ihave %hfl0 := monoNatLbOwn_valid γc 1 (uint.nat (metaIdx Dl)) f $$ HcapA Hcap
  have hfl := hfl0.2
  ihave %hn := bootBit_noRecord g.γb _ n w' $$ [Hbit]
  · iframe Hbit Hgd
  ihave HK := dsKBP_mono c.γ hn d.prov Dl Dn $$ HK
  iunfold dsKBP at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, #HcN, #Hcn⟩
  ihave %h0all := floor_lb_all γf f d $$ Ha Hlb0
  icases born_records L c.γsd g.γrc γf WLb d A2 SD f (gnAtB_rcAtF hg) hSD $$ HSD Ha Hrow
      with ⟨Ha, Hrow, %h2⟩
  have hcmp : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C1 -∗ ⌜C <+: C1 ∨ C1 <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C1
  ihave %hc := hcmp $$ Hc0 Hc1
  obtain ⟨C', hCe, hC', hIl, hIn⟩ : ∃ C', (C' = C1 ∨ C' = C) ∧ C <+: C' ∧
      Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn) := by
    rcases hc with h | h
    · exact ⟨C1, .inl rfl, h, hI.1, hI.2.1⟩
    · exact ⟨C, .inr rfl, List.prefix_refl C, Skel.Model.Img_prefix h hI.1, Skel.Model.Img_prefix h hI.2.1⟩
  let d0 : DA := {d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps}
  have hcur : MOk (P := skelP) C' (dataAOf (daCur d0 Dl Dn)) (A ++ A2) := by
    obtain ⟨D0, hdb⟩ : ∃ D0, d.db = some D0 := by
      have := hM.2.2.1
      cases h : d.db with
      | none => simp [h] at this
      | some D0 => exact ⟨D0, rfl⟩
    have h0 := h0all D0 hdb
    refine MOk_bornKeepK d (by intro j; omega) hM hfl ?_ hdb hC' hIl hIn (by omega) hI.2.2 h2
    intro j hj
    rw [hr] at hj
    cases hj
    exact ⟨by omega, by intro i hit; omega⟩
  have hresult : (ko = some (k, Ds) ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest d0 Dl D') ∨
      (ko = none ∧ d' = daRestRen d0 (uint.nat k) Ds) := by
    rcases hout with h | h
    · exact .inl ⟨h.1, h.2.2⟩
    exact .inr ⟨h.1, h.2.2.2⟩
  -- (I-S; WAL lead 89) the rename's first notification `□ WLb k` through the crash law: the crashed WAL is synced, or
  -- `NR w'` (base: `walSyncedIn` from `WLb` alone)
  ihave #Hsy : ⌜walSyncedIn (walOf w')⌝ ∨ NR w' $$ []
  · ihave #Hrc := HrcL
    iunfold rmCrashLaw at Hrc
    ihave #Hk := Hrc $$ %(uint.nat k) %({ d with db := none }) %(fun D hD => by simp at hD) %k []
    · iunfold rmLiveF
      rw [rmAt_of_pos (by omega)]
      iframe Hw; ipureintro; exact Nat.le_refl _
    iunfold rmLawWN at Hk
    icases Hk with ⟨-, (⟨%hs, -⟩ | #Hn)⟩
    · ileft; ipureintro; exact hs
    · iright; iexact Hn
  icases bornRunRen_rest L' R0 c γf WLb NR w' (img L') eqD M E d d' Dl Dn D' Ds k ko u f
      hfu hfl hI.2.2 hu hi hresult $$ Hw HrcL [] Hdet Ha Hraw with ⟨Ha, Hraw', %hsn⟩
  · iintro !> %j %D %hj
    icases Hsv $$ %j %D %hj with ⟨%i, %V, %hV, #Hs, #Hi⟩
    iexists i, V
    isplitr; · ipureintro; exact hV
    isplitr
    · iapply (show snapSaved (hG := ⟨G, atCtxD L⟩) c.γsd i ⊢ snapSaved (hG := ⟨G, atCtxD L'⟩) c.γsd i from by
        unfold snapSaved; exact .rfl) $$ Hs
    iintro !>; iapply Himg $$ Hi
  ihave #Hdc : dbCertP (hG := ⟨G, atCtxD L'⟩) c.γ (noRecord w') d'.prov D' $$ []
  · iapply dbCertP_gen G L L' c.γ (noRecord w') d'.prov D'
    rcases hout with ⟨-, -, hD', rfl⟩ | ⟨-, -, rfl, rfl⟩
    · iapply dbCertP_daRest d0 Dl Dn D' hD' c.γ (noRecord w')
      iframe HcL HcN Hcn
    · simp only [daRestRen]
      iapply dbCertP_mono c.γ (o := False) (o' := noRecord w') False.elim _ _
      iapply (dbCertP_false c.γ (o := False) id _ _).2 $$ Hcs
  have hpr : d'.pend = none ∧ d'.ren = none := by
    rcases hresult with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hret : f ≤ uint.nat (metaIdx D') ∧
      ∀ j, d.snaps !! j ≠ none → j ≤ uint.nat (metaIdx D') ∨ d'.snaps !! j ≠ none := by
    have hlo : f ≤ uint.nat (metaIdx D') ∧ min u (uint.nat (metaIdx Dl)) ≤ uint.nat (metaIdx D') := by
      have := hI.2.2
      rcases hout with ⟨-, -, hD', -⟩ | ⟨-, -, rfl, -⟩
      · rcases hD' with rfl | rfl <;> omega
      omega
    refine ⟨hlo.1, ?_⟩
    intro j hj
    by_cases hle : j ≤ uint.nat (metaIdx D')
    · exact .inl hle
    right
    have hkeep : d0.snaps !! j ≠ none := by
      simp [d0, snapsKeep_lookup, (show min u (uint.nat (metaIdx Dl)) < j by omega)]
      exact hj
    rcases hout with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact hkeep
    simp only [daRestRen]
    rw [GMap.lookup_delete_ne _ (by omega)]
    exact hkeep
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath' [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  imodintro
  iexists daCur d0 Dl Dn, d', C', f
  iframe Ha Hrow
  isplitr
  · rcases hCe with rfl | rfl
    · iexact Hc1
    · iexact Hc0
  isplitr; · ipureintro; exact ⟨hC', hcur, hac, rfl, rfl, D', hdb', hret⟩
  isplitr; · iexact Hsy
  iapply restDBRPN_w c img eqD NR w' L' _
  iunfold RestDBRP
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, idb, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), D', M, E
  isplitr
  · ipureintro
    refine ⟨hrd, probeSettled_namesOf V' hV2 jd _ ht1, probeSettled_namesOf V' hV2 jm _ ht2, namesOf_nil_settled V' hV2 js _,
      dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, hdb', ?_, hsn⟩
    rw [memberCrash.namesOf_only_cur]; exact hdbV
  iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hdc Hraw' Hroot

/-- I-S, I-B. Open the running registries once at crash. A journaled
rename reads the replacement image and both original handles on the same cut. -/
theorem bornRunRen_pending (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF) {o : Nat}
    (w' : Robust.WalAbs) [Persistent (NR w')] (d : DA) (R : Roots) (C : List LogEntry)
    (A A2 : List Nat) (SD : Nat → IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hgn : gnAtB g γf) (k : w64) (p : Option (Ino × NamesH)) (u : Nat)
    (r : GName × Ino × Option Nat × GName) (logged : Bool) (owner : Option GName) (hren : d.ren ≠ none)
    (hM : MOk (P := skelP) C (dataAOf d) A) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      rmCrashLaw WLb NR w' -∗
      skelClb c.γ.cl C -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.running (some k) p u r logged owner) -∗ recRowB g.γrc γf WLb d -∗
      takeRowB g γf WLb (some k) -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry) (f : Nat), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d') ∧
          dcur.ren = d.ren ∧ dcur.prov = d.prov ∧
          ∃ D, d'.db = some D ∧ f ≤ uint.nat (metaIdx D) ∧
            ∀ j, d.snaps !! j ≠ none → j ≤ uint.nat (metaIdx D) ∨ d'.snaps !! j ≠ none⌝ ∗
        -- (I-S; WAL lead 89) the journaled rename's bound: the crashed WAL's evidence, or the non-return witness
        (⌜walSyncedIn (walOf w')⌝ ∨ NR w') ∗
        monoNatAuthOwn γf 1 f ∗ recRowB g.γrc γf WLb d ∗ RestDBwN c img eqD NR w' L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #HrcL #Hc0 #Hcr #Hgd #Hh H Hrow Htr #HSD Hin Hic
  isimp only [dataBodyB] at H
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, #Hid, %Rreg, %M0, #HpRreg, #HpM0, #Hsh, #Himgs⟩
  icases H with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, -, -, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, -, Hfr, Hroot, -⟩, #Hsn, #Hfl⟩
  ihave %eR := dataPin_agreeB g.γR R0 Rreg $$ HpR HpRreg
  subst eR
  have hr : d.ren = some (uint.nat k) := (Or.resolve_left hpr.2.1 hren).1
  have hu := hpr.2.2.1 k rfl
  isimp only [hr, runDbB] at Hdbn
  icases Hdbn with ⟨%Ds, %is, %xr, %er, %hD, Hsrc, Hren, #Hpath, #Hpin, -, #Hcs, #Hw, Hfs⟩
  have hsD : d.snaps.lookup (uint.nat k) = some Ds := hD.1
  iinv Hinv with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc3 Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK, HrS⟩
  icases runFileB_read c L γf g r.2.1 γt i0 d.prov γc owner $$ [HrO HrK Hpk Htok] with ⟨HrO, HrK, Hci, Htok⟩
  · iframe HrO HrK Hpk Htok
  ihave ⟨HrS, #Hdir⟩ := Robust.dataReg_lookup g.γS (dirHB c img L γf WLb) (γk, γl, γh) $$ [HrS]
  · iframe HrS Hps
  icases bigSepM_frameB (imgRdB img L g)
      (fun (j : Nat) (D' : backend.Data) => iprop(∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V))
      (fun (j : Nat) (D' : backend.Data) => iprop(∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ □ img L k V))
      (fun j D' => by
        iintro ⟨Hrd, %k, %V, %hk, #Hs, Hp⟩
        icases imgPinB_read img L g k V $$ [Hrd Hp] with ⟨Hrd, #Hi⟩
        · iframe Hrd Hp
        iframe Hrd
        iexists k, V
        iframe Hs Hi
        ipureintro; exact hk) d.snaps $$ [HrI Hsn] with ⟨Hrd, #Hsn'⟩
  · iframe Hsn
    iunfold imgRdB
    iframe HrI
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  icases imgPinB_read img L g k Ds $$ [Hrd Hpin] with ⟨Hrd, #Hik⟩
  · iframe Hrd Hpin
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  imod Hclose $$ [HrI HrO HrK HrS] with -
  · inext
    iunfold dataHBB
    iframe HrI HrO HrK HrS
  iunfold dirHB at Hdir
  icases Hdir with ⟨#Hdir, #Hacc⟩
  ihave Hkeep : snapDirKeepR (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) $$ [Htk]
  · iunfold snapDirKeepR
    iexists γk, γl, γh
    iframe Hdir Htk Hacc
  ihave Hroot := dataRootCB_join c L R0 $$ [Hroot]
  · iframe Hroot Hos Hab Hsh
  iapply bornRunRen_recover Q L L' V' c R R0 k jd jm js i0 is hd hm xr er Ds img eqD
    γt d u hu hr hsD hD.2 γf γc g SD WLb NR hgn hf.1 hf.2.1 hfs hdf hQ hSD C A A2 w' hM
    $$ Himg Hdet HrcL Hgd Hc0 HSD Hw Hfr Hrow Htr Hfl [] Hcpy H2 H3 Hcd Hcm Hsrc Hren Hpath Hik Hcs Hfs
      Hc1 Hci Htok Hc2 Hkeep Hroot Hid Hin Hic Hcr
  iintro !> %j %D' %hj
  iapply (BigSepM.bigSepM_lookup
    (Φ := fun (j : Nat) (D' : backend.Data) => iprop(∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ □ img L k V))
    hj) $$ Hsn'

end liveRename

/-! ## The born store's crash law -/

/-- (I-S; WAL lead 60) **The crash law takes the registry back** (`floorInvB_take`), reading the representation's half
of the store's abstract state against the crash law's half first. -/
theorem floorInvB_takeEq (L : GooseLocalGS GF) (γr γs γd γf : GName) (d0 d : DA) {q : Qp} :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    floorInvB γr γs γd γf ∗ crashed ∗ dataAbsU γd (1 : Qp).half d0 ∗ dataAbsU γd q d ⊢
      |={⊤}=> floorReg γr γs γf ∗ ⌜d = d0⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hfi, #Hcr, Hw, Hda⟩
  iunfold dataAbsU at Hw Hda
  icombine Hw Hda gives %h
  obtain ⟨-, he⟩ := h
  subst he
  imod floorInvB_take ⊤ CoPset.subseteq_top γr γs γd γf q d0 d0 $$ [Hfi Hcr Hw Hda] with ⟨Hreg, -⟩
  · iframe Hfi Hcr
    iunfold dataAbsU
    iframe Hw Hda
  imodintro
  iframe Hreg
  ipureintro; rfl

/-- (I-S; WAL lead 63, T3 `W*`, WAL lead 89) **The born store's crash law at `W* := WLb ∨ NRw` with the floor retired
at the evidence `pw`** (`dataStoreR_crashN.spec` core): runs `dataStoreB` at `W* := fun j => iprop(WLb j ∨ NRw)`,
converts `rmLiveB γf W*` to `rmLawWN NR' w' d'` via `rmCrashLaw_of_NR` (no standalone `hnb`), takes back
`floorReg c.γr c.γsd γf` via `floorInvB_takeEq`, and outputs the joint rename/provenance bound `WLb j ∨ NR w`,
`RestDBwN ... NR' w' L' d'`, `floorReg`, and the retired floor: at `pw` (every arm freezes at `pw` through `floorPw`,
the floor's witness giving `pw`), or at `True` beside `NR' w'` when a rename's bound is `NRw` (the `ren` arm and a
journaled rename: agy-1's retired-floor alternative on torn). `hpw`: the crashed WAL's synced record gives `pw`
(a rename's `WLb` bound). `crashCoreF_law_holds` takes `pw := walSyncedIn (walOf w')`, `floorPw` from the HN wand. -/
theorem dataStoreB_crashCoreN (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) (NRw : IProp GF)
    (NR NR' : Robust.WalAbs → IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (d : DA) (C : List LogEntry) (A A2 : List Nat) (w w' : Robust.WalAbs)
    [Persistent (NR' w')]
    (hM : MOk (P := skelP) C (dataAOf d) A) (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w'))
    (pw : Prop) (hpw : walSyncedIn (walOf w') → pw) (key : Option GName := none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let W : Nat → IProp GF := fun j => iprop(WLb j ∨ NRw);
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (NRw -∗ NR w ∗ NR' w') -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) -∗ □ bootOpened g.γb -∗
      skelClb c.γ.cl C -∗ dataStoreB c img eqD L g γd γf W (defrag := key) -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      floorPw γf pw ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d')⌝ ∗
        (□ ∀ j, ⌜dcur.ren = some j ∨ dcur.prov = some j⌝ -∗ WLb j ∨ NR w) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(floorRet γf d' pw ∨ (floorRet γf d' True ∗ NR' w'))) ∗
        RestDBwN c img eqD NR' w' L' d' ∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorReg c.γr c.γsd γf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro W
  iintro #Hwlw #Hnr #Hgd #Hop #Hc0 #HDS Hda #HSD Htok Hcd #Hcr #Hpw
  ihave #HpwU : □ (floorNz γf -∗ ⌜pw⌝) $$ []
  · ihave #H := Hpw
    iunfold floorPw at H
    iexact H
  ihave #HpwT := floorPw_true (GF := GF) γf
  ihave #HrcL : rmCrashLaw W NR' w' $$ []
  · iapply rmCrashLaw_of_NR WLb NRw NR' hcG $$ Hwlw []
    iintro !> Hn
    icases Hnr $$ Hn with ⟨-, Hn'⟩
    iexact Hn'
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, %hpure, #Hh, #Hfi⟩
  obtain ⟨hgn, hfs, hdf⟩ := hpure
  iunfold dataTokB at Htok
  iinv Hinv with Hb Hclose
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d0, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, -, %ph, -, Htr, Hb⟩
  ihave Htr : takeRowB g γf W ph.inst $$ [Htr]
  · cases key <;> isimp only [bornTakeRowB] at Htr <;> icases Htr with ⟨Htr, -⟩ <;> iexact Htr
  let defrag := (bornModeB true key ph).isSome
  ihave Hb : dataBodyB c eqD L γf g W n d0 ph defrag $$ [Hb]
  · dsimp only [defrag]
    cases h : bornModeB true key ph <;> isimp only [h] at Hb
    · iExactEq Hb; rfl
    icases Hb with ⟨-, Hb⟩; iExactEq Hb; rfl
  -- (I-S; WAL lead 60) the registry back from the store's invariant
  imod floorInvB_takeEq L c.γr c.γsd γd γf d0 d $$ [Hfi Hcr Hw Hda] with ⟨Hfreg, %e⟩
  · iframe Hfi Hcr Hw Hda
  subst e
  ihave #Hwl : □ (∀ j, ⌜d.ren = some j ∨ d.prov = some j⌝ -∗ WLb j ∨ NR w) $$ []
  · iintro !> %j %hj
    ihave Hwj : W j $$ []
    · iapply optLb_some W j
      iapply optLb_orFalse
      rcases hj with hj | hj
      · rw [← hj]; iexact Hlr
      · rw [← hj]; iexact Hlp
    icases Hwj with (Hwl0 | Hn0)
    · ileft; iexact Hwl0
    · iright; icases Hnr $$ Hn0 with ⟨Hn1, -⟩; iexact Hn1
  icases Hcd with ⟨⟨%R, Hin⟩, Hic⟩
  ihave #Himg := hImg
  ihave #Hdet := hDet
  cases ph with
  | rest v p k sp hd =>
    ihave Hb : dataBodyB c eqD L γf g W n d (.rest v p k sp hd) $$ [Hb]
    · iExactEq Hb; rfl
    imod bornRest_crashN Q L L' V' c img eqD γf g W NR' n v p k sp hd w' d R C A A2 SD hfs hdf hM hSD (gnAtB_rcAtF hgn)
        pw
      $$ Himg HrcL Hh Hbit Hgd Hop Hb Hrow HSD Hin Hic Hpw
      with ⟨%hok, #HFR, HR⟩
    imodintro
    iexists d, d, C
    iframe Hc0 HR Hfreg
    isplitr; · ipureintro; exact ⟨List.prefix_refl C, hok.1, hok.2⟩
    isplitr; · iexact Hwl
    ileft; iexact HFR
  | ropen j γo γc odb owner =>
    ihave Hb : dataBodyB c eqD L γf g W n d (.ropen j γo γc odb owner) $$ [Hb]
    · iExactEq Hb; rfl
    iunfold bootOpened at Hop
    ihave %hn1 := monoNatLbOwn_valid g.γb (1 : Qp).half n 1 $$ Hbit Hop
    have hn1 := hn1.2
    imod bornROpen_crashN Q L L' V' c img eqD γf g W NR' w' d R C A A2 SD hfs hdf hQ hSD (gnAtB_rcAtF hgn)
        (.inl (by omega)) pw
      $$ Himg HrcL Hc0 Hcr Hgd Hh Hb Hrow HSD Hin Hic Hpw
      with (⟨%Dl, %Dn, %D', %C', #HC', %hok, -, #HFR, HR⟩ | ⟨%h0, -⟩)
    rotate_left
    · exfalso; have := h0.1; omega
    ihave HR := restDBRPN_w c img eqD NR' w' L' _ $$ HR
    imodintro
    iexists daCur d Dl Dn, daRest d Dl D', C'
    iframe HC' HR Hfreg
    isplitr; · ipureintro; exact ⟨hok.1, hok.2.1 hM, hok.2.2.1⟩
    isplitr
    · iintro !> %j %hj
      iapply Hwl
      ipureintro
      first | exact hj | simpa [daCur] using hj
    ileft; iexact HFR
  | ren j =>
    ihave Hb : dataBodyB c eqD L γf g W n d (.ren j) $$ [Hb]
    · iExactEq Hb; rfl
    -- (I-S; WAL lead 87, lead 89) the renamed index's bound: `WLb j` gives the crashed WAL's evidence, `NRw` the
    -- non-return witness beside the floor retired at `True`
    by_cases hr : d.ren = some j
    case neg =>
      imod bornRen_crashN Q L L' V' c img eqD γf g W NR' w' d j R C A A2 SD hfs hdf hM hSD (gnAtB_rcAtF hgn)
          pw (fun h => absurd h hr)
        $$ Himg Hdet HrcL Hh Hb Hrow HSD Hin Hic Hpw
        with ⟨%d', %hok, #HFR, HR⟩
      ihave HR := restDBN_w c img eqD NR' w' L' _ $$ HR
      imodintro
      iexists d, d', C
      iframe Hc0 HR Hfreg
      isplitr; · ipureintro; exact ⟨List.prefix_refl C, hok.1, hok.2⟩
      isplitr; · iexact Hwl
      ileft; iexact HFR
    ihave Hwj : W j $$ []
    · iapply optLb_some W j
      iapply optLb_orFalse
      rw [← hr]; iexact Hlr
    icases Hwj with (Hwj | Hnj)
    · ihave %hw := Hwlw $$ %j Hwj
      imod bornRen_crashN Q L L' V' c img eqD γf g W NR' w' d j R C A A2 SD hfs hdf hM hSD (gnAtB_rcAtF hgn)
          pw (fun _ h0 => hpw (walSyncedIn_of_pos_crash (hw.2 h0) hcG))
        $$ Himg Hdet HrcL Hh Hb Hrow HSD Hin Hic Hpw
        with ⟨%d', %hok, #HFR, HR⟩
      ihave HR := restDBN_w c img eqD NR' w' L' _ $$ HR
      imodintro
      iexists d, d', C
      iframe Hc0 HR Hfreg
      isplitr; · ipureintro; exact ⟨List.prefix_refl C, hok.1, hok.2⟩
      isplitr; · iexact Hwl
      ileft; iexact HFR
    · icases Hnr $$ Hnj with ⟨-, #Hn'⟩
      imod bornRen_crashN Q L L' V' c img eqD γf g W NR' w' d j R C A A2 SD hfs hdf hM hSD (gnAtB_rcAtF hgn)
          True (fun _ _ => trivial)
        $$ Himg Hdet HrcL Hh Hb Hrow HSD Hin Hic HpwT
        with ⟨%d', %hok, #HFR, HR⟩
      ihave HR := restDBN_w c img eqD NR' w' L' _ $$ HR
      imodintro
      iexists d, d', C
      iframe Hc0 HR Hfreg
      isplitr; · ipureintro; exact ⟨List.prefix_refl C, hok.1, hok.2⟩
      isplitr; · iexact Hwl
      iright; iframe HFR Hn'
  | running x p u r logged owner mode =>
    isimp only [BornPh.inst] at Htr
    by_cases hren : d.ren = none
    case neg =>
      cases x with
      | none =>
        isimp only [dataBodyB] at Hb
        icases Hb with ⟨%hs, -⟩
        exact absurd hs.2.1 hren
      | some k =>
        -- A logged snapshot rename and a defrag loan are disjoint.
        ihave Hb : dataBodyB c eqD L γf g W n d (.running (some k) p u r logged owner) $$ [Hb]
        · cases h : bornModeB true key (.running (some k) p u r logged owner mode)
          · isimp only [defrag, h] at Hb; iExactEq Hb; rfl
          isimp only [defrag, h, Option.isSome, dataBodyB, runDbWindowB] at Hb
          icases Hb with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf,
            HpR, Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Hmr, Hsc, Hw, Hl, Hps, Hrest⟩, Hsn, Hfl⟩
          icases Hw with (⟨-, Hdbn, Hpk, Htok⟩ | ⟨%ρ, %he, -⟩)
          · isimp only [dataBodyB]
            iframe Hsn Hfl
            isplitr; · ipureintro; exact hpr
            iexists R0, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
            iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hl Hpk Hps Htok Hrest
            ipureintro; exact hf
          exact absurd he.2 hren
        imod bornRunRen_pending Q L L' V' c img eqD γf g W NR' w' d R C A A2 SD hfs hdf hQ hSD
            hgn k p u r logged owner hren hM
          $$ Himg Hdet HrcL Hc0 Hcr Hgd Hh Hb Hrow Htr HSD Hin Hic
          with ⟨%dcur, %d', %C', %f, #HC', %hok, #Hsy, Ha, Hrow, HR⟩
        obtain ⟨D, hdb, hfD, hsD⟩ := hok.2.2.2.2.2
        -- (WAL lead 63, lead 89) the journaled rename's bound: the crashed WAL's synced record retires the floor at
        -- `pw`, the non-return witness at `True`
        icases Hsy with (%hsy | #Hn')
        · imod floorRet_freezeAt ⊤ γf g.γrc W f d d' pw (gnAtB_rcAtF hgn)
              (fun j hj => .inr ⟨D, hdb, by omega⟩) (fun _ => hpw hsy)
              (fun j hj => ⟨(hsD j hj).elim (fun h => .inr (.inl ⟨D, hdb, h⟩)) (fun h => .inr (.inr h)),
                fun hn => absurd (hpw hsy) hn⟩)
            $$ [Ha Hrow] with #HFR
          · iframe Ha Hrow
            iintro !> %k -
            ipureintro; exact hpw hsy
          imodintro
          iexists dcur, d', C'
          iframe HC' HR Hfreg
          isplitr; · ipureintro; exact ⟨hok.1, hok.2.1, hok.2.2.1⟩
          isplitr
          · rw [hok.2.2.2.1, hok.2.2.2.2.1]
            iexact Hwl
          ileft; iexact HFR
        · imod floorRet_freezeAtT ⊤ γf g.γrc W f d d' (gnAtB_rcAtF hgn)
              (fun j hj => .inr ⟨D, hdb, by omega⟩)
              (fun j hj => by
                rcases hsD j hj with h | h
                · exact .inr (.inl ⟨D, hdb, h⟩)
                · exact .inr (.inr h)) $$ [Ha Hrow] with #HFR
          · iframe Ha Hrow
          imodintro
          iexists dcur, d', C'
          iframe HC' HR Hfreg
          isplitr; · ipureintro; exact ⟨hok.1, hok.2.1, hok.2.2.1⟩
          isplitr
          · rw [hok.2.2.2.1, hok.2.2.2.2.1]
            iexact Hwl
          iright; iframe HFR Hn'
    -- (I-S; WAL lead 87, lead 89) the run keeps a held image when the floor's witness is refuted (`¬ pw`, every
    -- positive index) or above the payload's durable data; a removal's receipt at a kept positive index makes the
    -- floor positive, hence its witness, hence `pw`
    ihave Hb : dataBodyB c eqD L γf g W n d (.running x p u r logged owner) defrag $$ [Hb]
    · iExactEq Hb; rfl
    imod bornRun_crashN Q L L' V' c img eqD γf g W NR' w' d R C A A2 SD hfs hdf hQ hSD (gnAtB_rcAtF hgn) hgn
        (fun Dl j => (¬ pw ∧ 0 < j) ∨ uint.nat (metaIdx Dl) < j)
        (fun Dl j h => Nat.le_of_not_lt (not_or.1 h).2) x p u r logged owner hren pw
        (fun Dl j h => by
          have h1 := (not_or.1 h).1
          by_cases hj : j = 0
          · exact .inl hj
          · exact .inr (Classical.byContradiction fun hp => h1 ⟨hp, Nat.pos_of_ne_zero hj⟩))
        iprop(True) defrag
      $$ Himg Hdet HrcL Hc0 Hcr Hgd Hh Hb Hrow Htr [] HSD Hin Hic Hpw []
      with ⟨%Dl, %Dn, %D', %C', #HC', %hok, -, #HFR, HR, -⟩
    · iintro !> %γc %k %Dl %Dn %_ %hk ⟨Hfr, -⟩ HK Hrm
      rcases hk with ⟨hnp, hk0⟩ | hk
      · ihave #Hn := kbStageB_rmLive_nz L c γf γc g.γb d.prov W Dl Dn k hk0 $$ Hfr HK Hrm
        ihave %hp := HpwU $$ Hn
        exact absurd hp hnp
      · iapply kbStageB_rmLive_above L c γf γc g.γb d.prov W Dl Dn k hk $$ Hfr HK Hrm
    · ipureintro; trivial
    ihave HR := restDBRPN_w c img eqD NR' w' L' _ $$ HR
    imodintro
    iexists daCur { d with snaps := snapsKeep (fun j => (¬ pw ∧ 0 < j) ∨ uint.nat (metaIdx Dl) < j) d.snaps } Dl Dn,
      daRest { d with snaps := snapsKeep (fun j => (¬ pw ∧ 0 < j) ∨ uint.nat (metaIdx Dl) < j) d.snaps } Dl D', C'
    iframe HC' HR Hfreg
    isplitr; · ipureintro; exact ⟨hok.1, hok.2.1 hM, hok.2.2.1⟩
    isplitr
    · iintro !> %j %hj
      iapply Hwl
      ipureintro
      first | exact hj | simpa [daCur] using hj
    ileft; iexact HFR

end arms

end Skel
end etcd_dist
end EtcdGrove
end Perennial
