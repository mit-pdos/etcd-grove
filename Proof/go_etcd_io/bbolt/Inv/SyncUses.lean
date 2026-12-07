/-
**`fdatasync`'s uses inside bbolt, as lemmas over its one spec** (#88, coordinator-E 7449513246: until
then eight specs, one per caller, each with its own proof; now corollaries, not specs). Each is
`fdatasync.spec` at one instance, the caller's share opened into the writer's share `bWShare p a m bs`
and the ranges it holds, and closed again afterwards:

* `fdatasync.wp_H`, `fdatasync.wp_H0`: the spec on held ranges (`P := bRanges p R`, `E := ⊤`), its
  coverage `run` in crash mode or on one covering run (`plainCov`), else `noBytes`; with the create
  entry `xo`, or without (`H0`: the former `fdatasync.spec`). The others are over them.

* `fdatasync.wp_W`, `fdatasync.wp_plain`: outside a crash invariant, no bytes (`R := []`; `DB.init`'s
  syncs, `Tx.writeMeta`'s plain one); the file `{ path := p.path, ino := i }`.
* `fdatasync.wp_S`: outside a crash invariant, the file's bytes from offset 0 as one covering run
  (`plainCov`; `Open`'s sync before the mapping).
* `fdatasync.wp_R`: `bMeta p C L m` (`a` idle at `C`, `a' := a`), the slots `S` the caller holds as
  the ranges (`slots_ranges`), in either mode (`DB.Close`, `Tx.write`, `Open`'s sync after the
  freelist).
* `fdatasync.wp_C`: `bMetaCm` (`a` committing), `a'` idle at `C'` (`Tx.writeMeta`'s second sync in
  crash mode).
* `fdatasync.wp_Pz`: `bMetaPz` (`a` poisoning), `a'` idle at `C.setSlot (pzSlot C) pg` (`Open`'s sync
  after the poisoning).
* `fdatasync.wp_I`, `fdatasync.wp_ID` (`Inv/SyncUsesInit.lean`, beside `DB.init`'s crash-mode proof
  only): `bFileI` (`a = initA`, every byte held), `a'` itself or `initDoneA` (`DB.init`'s two syncs in
  crash mode).

`bMetaG`/`bMeta`/`bMetaCm`/`bMetaPz`/`bFileI` are unchanged: they are related to `bWShare` here, by
their `_own`/`_of_own` laws.
-/
module

public import Spec.go_etcd_io.bbolt.fdatasync
public import Proof.go_etcd_io.bbolt.Inv.Store

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

/-! ## The slots as ranges -/

section slots
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- The slots `S`' ranges: each slot `s` at `4096 * s`, its bytes' values `g s`. -/
def slotRel (g : Nat → List w8) (s : Nat) (r : Nat × List ByteG) : Prop :=
  r.1 = 4096 * s ∧ r.2.map Prod.fst = g s

theorem slots_ranges (p : BFile) (g : Nat → List w8) : ∀ S : List Nat,
    ([∗list] s ∈ S, osSlot (GF := GF) p s (g s)) ⊢
      ∃ R : List (Nat × List ByteG), bRanges p R ∗ ⌜List.Forall₂ (slotRel g) S R⌝
  | [] => by
    iintro -
    iexists []
    isplitl
    · unfold bRanges; iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; exact List.Forall₂.nil
  | s :: S => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hs, H⟩
    iunfold osSlot at Hs
    icases Hs with ⟨%xs, Hxs, %hx⟩
    icases slots_ranges p g S $$ H with ⟨%R, HR, %hR⟩
    iexists (4096 * s, xs) :: R
    isplitl
    · unfold bRanges; iapply BigSepL.bigSepL_cons.2; iframe
    ipureintro; exact List.Forall₂.cons ⟨rfl, hx⟩ hR

theorem ranges_slots (p : BFile) (g : Nat → List w8) : ∀ (S : List Nat) (R : List (Nat × List ByteG)),
    List.Forall₂ (slotRel g) S R →
    bRanges (GF := GF) p R ⊢ [∗list] s ∈ S, osSlot (GF := GF) p s (g s)
  | [], [], _ => by iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | s :: S, r :: R, List.Forall₂.cons h hR => by
    unfold bRanges
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hr, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hr]
    · unfold osSlot; iexists r.2; rw [← h.1]; iframe; ipureintro; exact h.2
    iapply ranges_slots p g S R hR
    unfold bRanges; iexact H

theorem slotRel_same (g : Nat → List w8) : ∀ (S : List Nat) (R R' : List (Nat × List ByteG)),
    List.Forall₂ (slotRel g) S R → RSame R R' → List.Forall₂ (slotRel g) S R'
  | [], [], [], _, _ => List.Forall₂.nil
  | _ :: S, _ :: R, _ :: R', List.Forall₂.cons h hR, List.Forall₂.cons h' hR' =>
    List.Forall₂.cons ⟨h'.1.trans h.1, h'.2.trans h.2⟩ (slotRel_same g S R R' hR hR')

theorem slotRel_len {g : Nat → List w8} {s : Nat} {r : Nat × List ByteG} (h : slotRel g s r) :
    r.2.length = (g s).length := by
  rw [← h.2, List.length_map]

theorem slotRel_mem (g : Nat → List w8) : ∀ (S : List Nat) (R : List (Nat × List ByteG)),
    List.Forall₂ (slotRel g) S R → ∀ r ∈ R, ∃ s ∈ S, slotRel g s r
  | [], [], _, r, hr => by cases hr
  | s :: S, r0 :: R, List.Forall₂.cons h hR, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨s', hs', h'⟩ := slotRel_mem g S R hR r hr
      exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩

theorem slotRel_memS (g : Nat → List w8) : ∀ (S : List Nat) (R : List (Nat × List ByteG)),
    List.Forall₂ (slotRel g) S R → ∀ s ∈ S, ∃ r ∈ R, slotRel g s r
  | [], [], _, s, hs => by cases hs
  | s0 :: S, r0 :: R, List.Forall₂.cons h hR, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨r0, List.mem_cons_self, h⟩
    · obtain ⟨r', hr', h'⟩ := slotRel_memS g S R hR s hs
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩

theorem slotRel_disj (g : Nat → List w8) :
    ∀ (S : List Nat) (R : List (Nat × List ByteG)), List.Forall₂ (slotRel g) S R → S.Nodup →
      (∀ s ∈ S, (g s).length ≤ 4096) → RDisj R
  | [], [], _, _, _ => List.Pairwise.nil
  | s :: S, r :: R, List.Forall₂.cons h hR, hnd, hg => by
    have hnd' := List.nodup_cons.1 hnd
    refine List.Pairwise.cons (fun r' hr' k hk hk' => ?_)
      (slotRel_disj g S R hR hnd'.2 (fun x hx => hg x (List.mem_cons_of_mem _ hx)))
    obtain ⟨s', hs', h'⟩ := slotRel_mem g S R hR r' hr'
    have hne : s ≠ s' := fun e => hnd'.1 (e ▸ hs')
    have l1 := slotRel_len h; have l2 := slotRel_len h'
    have g1 := hg s List.mem_cons_self; have g2 := hg s' (List.mem_cons_of_mem _ hs')
    unfold rIn at hk hk'
    rw [h.1] at hk; rw [h'.1] at hk'
    rcases Nat.lt_or_gt_of_ne hne with hl | hl <;> omega

end slots

/-! ## The uses -/

/-- The crash invariant's value the uses outside one pass (`bWShare` ignores it there). -/
def plainA : BAbs := ⟨default, default, [], [], .idle⟩

section uses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`fdatasync.spec` on held ranges** (the former `fdatasync.spec` and `specC` together; its uses
below are over it): the ranges `R` the caller holds (`P := bRanges p R`, `E := ⊤`), the coverage `run` in
crash mode or when `R` is one run covering every byte that may not be durable (`plainCov`), else
`noBytes`. On success the share at `a'`, the ranges with the same values, the size and mappings kept,
and, in crash mode or when covering, the `OsMeta` synced and the ranges durable; `osCommittedO xo`. -/
theorem fdatasync.wp_H (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (a a' : BAbs) (m : OsMeta) (bs : List ByteG)
      (R : List (Nat × List ByteG)) (dqf dq : DFrac) (xo : Option Nat),
    bNsOk p → syncPrem (GF := GF) p a a' m bs R →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        osCreatedAtO (GF := GF) p.ino xo ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bWShare p a m bs ∗ bRanges p R }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗
        ((⌜err = interface.nil⌝ ∗ ∃ (m' : OsMeta) (R' : List (Nat × List ByteG)),
            bWShare p a' m' (bs.map (fun x => durB x.1)) ∗ bRanges p R' ∗ osCommittedO (GF := GF) xo ∗
            ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ RSame R R' ∧
              (p.cs ≠ none ∨ plainCov R m → m' = m.synced ∧ R' = rDur R)⌝) ∨
         (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ bWShare p a m bs ∗ bRanges p R)) }} := by
  intro db f fd p a a' m bs R dqf dq xo hns hpr
  classical
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, #Hcr, Hf, Hfo, Hfd, HW, HR⟩ HΦ
  let cv : SyncCov := if p.cs ≠ none ∨ plainCov R m then .run else .noBytes
  have hcm : p.cs ≠ none → (⊤ : CoPset) = ⊤ ∧ cv = .run := fun hs => ⟨rfl, ite_eq_left (Or.inl hs)⟩
  have hcov : bCovOk p cv m R := by
    intro hc hne
    by_cases hw : p.cs ≠ none ∨ plainCov R m
    · rcases hw with hw | ⟨lo, xs, rfl, hx⟩
      · exact absurd hc hw
      · refine ⟨lo, xs, rfl, ?_⟩
        have : cv = .run := ite_eq_left (Or.inr ⟨lo, xs, rfl, hx⟩)
        rw [this]; exact hx
    · exact absurd (ite_eq_right hw) hne
  iapply (h db f fd p a a' m bs cv xo dqf dq ⊤ (bRanges p R)
      (fun ok => bRanges p (if ok = true ∧ cv ≠ .noBytes then rDur R else R)) hns
      CoPset.subseteq_top hcm) $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
    iintro HR
    imodintro
    iexists R
    iframe HR
    isplitr
    · ipureintro; exact ⟨hcov, hpr⟩
    iintro %ok HR
    imodintro; iexact HR
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  icases Hr with (⟨%he, HR, HC, %c, HW⟩ | ⟨%he, #Hek, HR, HW⟩)
  · ileft
    isplitr
    · ipureintro; exact he
    iexists m.syncedBy cv c, (if true = true ∧ cv ≠ .noBytes then rDur R else R)
    iframe HW HR HC
    ipureintro
    refine ⟨OsMeta.syncedBy_size m cv c, OsMeta.syncedBy_maps m cv c, ?_, fun hw => ?_⟩
    · by_cases hn : cv = .noBytes
      · rw [ite_eq_right (fun h => h.2 hn)]; exact RSame.refl R
      · rw [ite_eq_left ⟨rfl, hn⟩]; exact RSame_rDur R
    · have hr : cv = .run := ite_eq_left hw
      rw [hr]
      exact ⟨rfl, ite_eq_left ⟨rfl, by decide⟩⟩
  · iright
    iframe HW Hek
    isplitr
    · ipureintro; exact he
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    iexact HR

/-- **`fdatasync.wp_H` with no create entry** (`xo := none`: the former `fdatasync.spec`). -/
theorem fdatasync.wp_H0 (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (a a' : BAbs) (m : OsMeta) (bs : List ByteG)
      (R : List (Nat × List ByteG)) (dqf dq : DFrac),
    bNsOk p → syncPrem (GF := GF) p a a' m bs R →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bWShare p a m bs ∗ bRanges p R }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗
        ((⌜err = interface.nil⌝ ∗ ∃ (m' : OsMeta) (R' : List (Nat × List ByteG)),
            bWShare p a' m' (bs.map (fun x => durB x.1)) ∗ bRanges p R' ∗
            ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ RSame R R' ∧
              (p.cs ≠ none ∨ plainCov R m → m' = m.synced ∧ R' = rDur R)⌝) ∨
         (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ bWShare p a m bs ∗ bRanges p R)) }} := by
  intro db f fd p a a' m bs R dqf dq hns hpr
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, Hf, Hfo, Hfd, HW, HR⟩ HΦ
  ihave #Hcr : osCreatedAtO (GF := GF) p.ino none $$ []
  · iapply osCreatedAtO_none
  iapply fdatasync.wp_H h db f fd p a a' m bs R dqf dq none hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  icases Hr with (⟨%he, %m', %R', HW, HR, -, %hm⟩ | H)
  · ileft
    isplitr
    · ipureintro; exact he
    iexists m', R'
    iframe HW HR
    ipureintro; exact hm
  · iright; iexact H

/-- **`fdatasync(db)` outside a crash invariant, no bytes held, an error witnessing `¬ FsNoErr`**
(`DB.init`'s syncs: the file `{ path := p.path, ino := i }`, `R := []`). -/
theorem fdatasync.wp_W (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (i : Ino) (m : OsMeta) (dqf dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd i) ∗
        osMeta i (DFrac.own 1) m }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd i) ∗
        (∃ m' : OsMeta, osMeta i (DFrac.own 1) m' ∗ ⌜m'.size = m.size ∧ m'.maps = m.maps⌝) ∗
        (⌜err = interface.nil⌝ ∨ ⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err) }} := by
  intro db f fd p i m dqf dq
  iintro %Φ ⟨#Hpk, #Hos, Hf, Hfo, Hfd, Hm⟩ HΦ
  let p' : BFile := { path := p.path, ino := i, cs := none }
  have hR : ⊢ bRanges (GF := GF) p' [] := by unfold bRanges; exact BigSepL.bigSepL_nil.2
  have hI : ⊢ bCsInv (GF := GF) p' := bCsInv_none rfl
  have h' := fdatasync.wp_H0 h db f fd p' plainA plainA m [] [] dqf dq (bNsOk_none rfl) (fun c hc => by cases hc)
  simp only [bWShare, p'] at h'
  ihave HR := hR
  ihave HI := hI
  iapply h' $$ [Hf Hfo Hfd Hm HR HI]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  icases Hr with (⟨%he, %m', %R', Hm, -, %hm⟩ | ⟨%he, #Hek, Hm, -⟩)
  · isplitl [Hm]
    · iexists m'; iframe; ipureintro; exact ⟨hm.1, hm.2.1⟩
    · ileft; ipureintro; exact he
  · isplitl [Hm]
    · iexists m; iframe; ipureintro; exact ⟨rfl, rfl⟩
    · iright; iframe #; ipureintro; exact he

/-- **`fdatasync(db)` outside a crash invariant, no bytes held** (`fdatasync.wp_W`, its error arm
forgetting `¬ FsNoErr`: `Tx.writeMeta`'s sync outside crash mode). -/
theorem fdatasync.wp_plain (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (i : Ino) (m : OsMeta) (dqf dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd i) ∗
        osMeta i (DFrac.own 1) m }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd i) ∗
        (∃ m' : OsMeta, osMeta i (DFrac.own 1) m' ∗ ⌜m'.size = m.size ∧ m'.maps = m.maps⌝) ∗
        (⌜err = interface.nil⌝ ∨ ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err) }} := by
  intro db f fd p i m dqf dq
  iintro %Φ Hpre HΦ
  iapply fdatasync.wp_W h db f fd p i m dqf dq $$ Hpre
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hm, Hr⟩
  iapply HΦ
  iframe Hf Hfo Hfd Hm
  icases Hr with (%he | ⟨%he, Hek⟩)
  · ileft; ipureintro; exact he
  · iright; iframe Hek; ipureintro; exact he.1

/-- **`fdatasync(db)` with the file's bytes `xs` from offset 0**, which hold every byte that may not
be durable, outside a crash invariant (`Open`'s sync before the mapping: `R := [(0, xs)]`,
`plainCov`). -/
theorem fdatasync.wp_S (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (i : Ino) (m : OsMeta) (xs : List ByteG) (dqf dq : DFrac),
    m.Covers 0 xs.length →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd i) ∗
        osMeta i (DFrac.own 1) m ∗ osBytes i 0 (DFrac.own 1) xs }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd i) ∗
        ((⌜err = interface.nil⌝ ∗ osMeta i (DFrac.own 1) m.synced ∗
            osBytes i 0 (DFrac.own 1) (xs.map (fun x => durB x.1))) ∨
         (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ osMeta i (DFrac.own 1) m ∗
            osBytes i 0 (DFrac.own 1) xs)) }} := by
  intro db f fd p i m xs dqf dq hcov
  iintro %Φ ⟨#Hpk, #Hos, Hf, Hfo, Hfd, Hm, Hxs⟩ HΦ
  let p' : BFile := { path := p.path, ino := i, cs := none }
  have hpc : plainCov [(0, xs)] m := ⟨0, xs, rfl, hcov⟩
  have hI : ⊢ bCsInv (GF := GF) p' := bCsInv_none rfl
  have hR1 : ∀ (lo : Nat) (ys : List ByteG),
      bRanges (GF := GF) p' [(lo, ys)] ⊣⊢ osBytes i lo (DFrac.own 1) ys := by
    intro lo ys; unfold bRanges
    exact BigSepL.bigSepL_singleton.trans (bBytes_none (p := p') rfl lo _ ys)
  have h' := fdatasync.wp_H0 h db f fd p' plainA plainA m [] [(0, xs)] dqf dq (bNsOk_none rfl) (fun c hc => by cases hc)
  simp only [bWShare, p'] at h'
  ihave HI := hI
  ihave HR := (hR1 0 xs).2 $$ Hxs
  iapply h' $$ [Hf Hfo Hfd Hm HR HI]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  icases Hr with (⟨%he, %m', %R', Hm, HR, %hm⟩ | ⟨%he, #Hek, Hm, HR⟩)
  · obtain ⟨-, -, -, hsy⟩ := hm
    obtain ⟨rfl, rfl⟩ := hsy (Or.inr hpc)
    ileft
    iframe Hm
    isplitr
    · ipureintro; exact he
    · have hR2 : bRanges (GF := GF) p' (rDur [(0, xs)]) ⊣⊢
          osBytes i 0 (DFrac.own 1) (xs.map (fun x => durB x.1)) := hR1 0 _
      iapply hR2.1 $$ HR
  · iright
    iframe Hm Hek
    isplitr
    · ipureintro; exact he
    · iapply (hR1 0 xs).1 $$ HR

/-- **`fdatasync(db)` of what was written since the last sync** (W1, `Tx.write`, `DB.Close`, `Open`):
the ranges `L` written since the last sync lie, in crash mode, inside the slots `S` the caller holds
(whole, inside the file); afterwards the ranges are synced (`L = []`) and, in crash mode, the crash
sizes are the size alone (`lo = hi = size`, what `writeMeta`'s commit point needs); an error only if
the file system can fail. `fdatasync.spec` at `bMeta`'s share (`a' := a`, idle at `C`), the slots as
the ranges. -/
theorem fdatasync.wp_R (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (C : CommitSt) (L : List (Nat × Nat)) (m : OsMeta)
      (S : List Nat) (g : Nat → List w8) (dqf dq : DFrac),
    bNsOk p →
    (p.cs ≠ none → S.Nodup ∧ (∀ s ∈ S, (g s).length = 4096 ∧ 4096 * (s + 1) ≤ m.size) ∧
      ∀ r ∈ L, ∀ k, r.1 ≤ k → k < r.1 + r.2 → k < m.size → k / 4096 ∈ S) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bMeta p C L m ∗ [∗list] s ∈ S, osSlot p s (g s) }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ([∗list] s ∈ S, osSlot p s (g s)) ∗
        ((⌜err = interface.nil⌝ ∗ ∃ m' : OsMeta, bMeta p C [] m' ∗
            ⌜m'.size = m.size ∧ m'.maps = m.maps ∧
              (p.cs ≠ none → m'.lo = m'.size ∧ m'.hi = m'.size)⌝) ∨
         (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ bMeta p C L m)) }} := by
  intro db f fd p C L m S g dqf dq hns hcr
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, Hf, Hfo, Hfd, Hm, HS⟩ HΦ
  icases slots_ranges p g S $$ HS with ⟨%R, HR, %hR⟩
  cases hc : p.cs with
  | none =>
    rw [bMeta_none hc]
    ihave HW : bWShare p plainA m [] $$ [Hm]
    · rw [bWShare_none hc]; iexact Hm
    iapply fdatasync.wp_H0 h db f fd p plainA plainA m [] R dqf dq hns (syncPrem_none hc _ _ _ _ _)
      $$ [Hf Hfo Hfd HW HR]
    · iframe; iframe #
    inext
    iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
    iapply HΦ
    iframe Hf Hfo Hfd
    icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, #Hek, HW, HR⟩)
    · isplitl [HR]
      · iapply ranges_slots p g S R' (slotRel_same g S R R' hR hm.2.2.1) $$ HR
      ileft
      isplitr
      · ipureintro; exact he
      iexists m'
      (try rw [bWShare_none hc]); (try rw [bMeta_none hc])
      iframe HW
      ipureintro; exact ⟨hm.1, hm.2.1, fun h => absurd rfl h⟩
    · isplitl [HR]
      · iapply ranges_slots p g S R hR $$ HR
      iright
      (try rw [bWShare_none hc]); (try rw [bMeta_none hc])
      iframe HW Hek
      ipureintro; exact he
  | some c =>
    have hsm : p.cs ≠ none := by rw [hc]; exact fun h => nomatch h
    obtain ⟨hnd, hsl, hcov⟩ := hcr hsm
    ihave #Hci := bCsInv_some p c hc $$ Hinv
    icases bMeta_own p c hc C L m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
    obtain ⟨hph, hcur, hdur, hfs, hxs⟩ := Hf
    imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
      $$ Hci Hown with ⟨Hown, %Hok⟩
    have hbl : bs.length = m.size := (Hok.1 hfs).1.1
    have hpr : syncPrem (GF := GF) p a a m bs R := by
      intro c' hc'
      rw [hc] at hc'; cases hc'
      refine ⟨slotRel_disj g S R hR hnd (fun s hs => Nat.le_of_eq (hsl s hs).1), ?_, ?_, ?_, ⟨.rfl, .rfl⟩⟩
      · intro r hr
        obtain ⟨s, hs, hrel⟩ := slotRel_mem g S R hR r hr
        have := slotRel_len hrel; rw [(hsl s hs).1] at this
        have h2 := (hsl s hs).2
        rw [hrel.1, this]; omega
      · intro b hb _ _
        by_cases hL : ∃ r ∈ L, r.1 ≤ b ∧ b < r.1 + r.2
        · left
          obtain ⟨r0, hr0, k1, k2⟩ := hL
          have hs := hcov r0 hr0 b k1 k2 hb
          obtain ⟨r', hr', hrel⟩ := slotRel_memS g S R hR _ hs
          refine ⟨r', hr', ?_⟩
          have := slotRel_len hrel; rw [(hsl _ hs).1] at this
          unfold rIn; rw [hrel.1, this]; omega
        · right
          have hb' : b < bs.length := by omega
          refine ⟨bs[b], List.getElem?_eq_getElem hb', ?_⟩
          refine hdur b bs[b] (List.getElem?_eq_getElem hb') fun r hr => ?_
          apply Classical.byContradiction; intro hn
          exact hL ⟨r, hr, by omega, by omega⟩
      · intro hD
        exact bDur_sync_idle a hph m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD)
    ihave HW : bWShare p a m bs $$ [Hown Ha]
    · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
    iapply fdatasync.wp_H0 h db f fd p a a m bs R dqf dq hns hpr $$ [Hf Hfo Hfd HW HR]
    · iframe; iframe #
    inext
    iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
    icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, -, -, -⟩)
    rotate_left
    · exact absurd hfs he.2
    obtain ⟨-, -, hRR, hsy⟩ := hm
    obtain ⟨rfl, rfl⟩ := hsy (Or.inl hsm)
    rw [bWShare_some hc]
    icases HW with ⟨Hown, Ha, -⟩
    iapply HΦ
    iframe Hf Hfo Hfd
    isplitl [HR]
    · iapply ranges_slots p g S (rDur R) (slotRel_same g S R _ hR hRR) $$ HR
    ileft
    isplitr
    · ipureintro; exact he
    iexists m.synced
    isplitl [Hown Ha]
    · iapply bMeta_of_own p c hc C [] m.synced (bs.map (fun x => durB x.1)) a
        ⟨hph, hcur, fun k x hk _ => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
        $$ [Hown Ha]
      iframe
    ipureintro; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **`fdatasync(db)`, a commit's second sync in crash mode** (W1, `Tx.writeMeta`): the new meta
page's bytes (its slot, `C'`'s current meta) the only ones written since the last sync
(`bMetaCm`); it succeeds (crash mode records `FsNoErr`), the crash invariant's value idle at `C'`
again (`fdatasync.spec` at `bMetaCm`'s share, `a'` idle at `C'`, `bDur_sync_commit`). -/
theorem fdatasync.wp_C (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (C' C : CommitSt) (m : OsMeta) (o : Nat)
      (ys : List ByteG) (dqf dq : DFrac),
    p.cs = some c → bNsOk p → o = 4096 * (C'.txid % 2) → ys.map Prod.fst = C'.slot C'.txid →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bMetaCm p C' C [(o, 4096)] m ∗ bBytes p o (DFrac.own 1) ys }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
        ∃ (m' : OsMeta) (ys' : List ByteG), bMeta p C' [] m' ∗ bBytes p o (DFrac.own 1) ys' ∗
          ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ ys'.map Prod.fst = ys.map Prod.fst⌝ }} := by
  intro db f fd p c C' C m o ys dqf dq hc hns ho hys
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, Hf, Hfo, Hfd, Hm, Hys⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMetaCm_own p c hc C' C [(o, 4096)] m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hprev, hdur, hfs⟩ := Hf
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    $$ Hci Hown with ⟨Hown, %Hok⟩
  have hD : BDur a ⟨m, bs, 0, 0, .idle⟩ := Hok.1 hfs
  have hbl : bs.length = m.size := hD.1.1
  have hCk := ((bDur_commit_iff hph).1 hD).2
  have hRc := hCk.2.1
  have h3 := refImg_hwm hRc
  have hsz : 12288 ≤ m.size := by
    have := Nat.mul_le_mul_right 4096 h3
    have : a.cur.hwm * 4096 ≤ m.lo := hCk.2.2.2.2.2.2.2.2.2.1
    have : m.lo ≤ m.size := hD.1.2.2.1
    omega
  have hp2 : C'.txid % 2 < 2 := Nat.mod_lt _ (by omega)
  have hyl : ys.length = 4096 := by
    have := congrArg List.length hys; simp only [List.length_map] at this
    rw [this]; have := slot_length hRc.mok C'.txid; rw [hcur] at this; exact this
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  have hin : ∀ r ∈ [(o, ys)], r.1 + r.2.length ≤ m.size := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; show o + ys.length ≤ _; omega
  ihave HR : bRanges p [(o, ys)] $$ [Hys]
  · iapply (bRanges_single p o ys).2; iexact Hys
  icases (bRanges_os p [(o, ys)]).1 $$ HR with ⟨HR, HG⟩
  rw [hdq]
  imod ranges_agree c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    (DFrac.own (1 : Qp).half) [(o, ys)] (fun r hr => by show _ ≤ bs.length; rw [hbl]; exact hin r hr)
    $$ Hci Hown HR with ⟨Hown, HR, %hag⟩
  have hys' : ys = (bs.drop o).take 4096 := by
    have := hag (o, ys) List.mem_cons_self; rw [hyl] at this; exact this
  ihave HR : bRanges p [(o, ys)] $$ [HR HG]
  · iapply (bRanges_os p [(o, ys)]).2; rw [hdq]; iframe
  have hw : ∀ k < 4096, (bs[4096 * (a.cur.txid % 2) + k]?).map Prod.fst =
      some (xb a.xcur (4096 * (a.cur.txid % 2) + k)) := by
    intro k hk
    have hb : o + k < bs.length := by omega
    have h1 : (bs[o + k]?).map Prod.fst = (C'.slot C'.txid)[k]? := by
      rw [← hys, List.getElem?_map, hys', List.getElem?_take, if_pos hk, List.getElem?_drop]
    have h2 : C'.slot C'.txid = bytesAt a.xcur o 4096 := by
      rw [← hcur, refImg_slot hRc, hcur, ← ho]
    have hxl := hRc.len
    have hxb : o + k < a.xcur.length := by
      have := Nat.mul_le_mul_right 4096 h3; omega
    rw [hcur, ← ho, h1, h2, bytesAt_getElem? _ _ _ _ hk]
    exact (xb_some _ _ hxb).symm
  let a' : BAbs := ⟨a.cur, a.prev, a.xcur, a.xprev, .idle⟩
  have hni : a.phase ≠ .init := by rw [hph]; intro h; cases h
  have hpr : syncPrem (GF := GF) p a a' m bs [(o, ys)] := by
    intro c' hc'
    rw [hc] at hc'; cases hc'
    refine ⟨List.pairwise_singleton _ _, hin, ?_, ?_, bR_phase c.cg a a' rfl rfl hni (by intro h; cases h)⟩
    · intro b hb _ _
      by_cases hL : o ≤ b ∧ b < o + 4096
      · left; exact ⟨(o, ys), List.mem_cons_self, by show o ≤ b ∧ b < o + ys.length; omega⟩
      · right
        have hb' : b < bs.length := by omega
        refine ⟨bs[b], List.getElem?_eq_getElem hb', ?_⟩
        refine hdur b bs[b] (List.getElem?_eq_getElem hb') fun r hr => ?_
        simp only [List.mem_singleton] at hr; subst hr; omega
    · intro hD'
      exact bDur_sync_commit a hph m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD')
        (by simpa using hw)
  ihave HW : bWShare p a m bs $$ [Hown Ha]
  · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
  iapply fdatasync.wp_H0 h db f fd p a a' m bs [(o, ys)] dqf dq hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, -, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  obtain ⟨-, -, -, hsy⟩ := hm
  obtain ⟨rfl, rfl⟩ := hsy (Or.inl (by rw [hc]; exact fun h => nomatch h))
  rw [bWShare_some hc]
  icases HW with ⟨Hown, Ha, -⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  isplitr
  · ipureintro; exact he
  iexists m.synced, ys.map (fun x => durB x.1)
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc C' [] m.synced (bs.map (fun x => durB x.1)) a'
      ⟨rfl, hcur, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  isplitl [HR]
  · simp only [rDur, List.map_cons, List.map_nil]
    iapply (bRanges_single p o _).1 $$ HR
  ipureintro
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.map_map]; rfl

/-- **`fdatasync(db)`, `Open`'s sync after it poisoned a meta slot, in crash mode** (T1b, bbolt
`c7bf5a9`'s `poisonInvalidMeta`): the poisoned page's bytes (slot `pzSlot C`, the page `pg`) the only
ones written since the last sync (`bMetaPz`); it succeeds (crash mode records `FsNoErr`), the crash
invariant's value idle at `C.setSlot (pzSlot C) pg` (the same data and txid; `fdatasync.spec` at
`bMetaPz`'s share, `bDur_sync_poison`). -/
theorem fdatasync.wp_Pz (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (C : CommitSt) (pg : List w8) (m : OsMeta)
      (o : Nat) (ys : List ByteG) (dqf dq : DFrac),
    p.cs = some c → bNsOk p → o = 4096 * pzSlot C → ys.map Prod.fst = pg →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bMetaPz p C pg [(o, 4096)] m ∗ bBytes p o (DFrac.own 1) ys }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
        ∃ (m' : OsMeta) (ys' : List ByteG), bMeta p (C.setSlot (pzSlot C) pg) [] m' ∗
          bBytes p o (DFrac.own 1) ys' ∗
          ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ ys'.map Prod.fst = ys.map Prod.fst⌝ }} := by
  intro db f fd p c C pg m o ys dqf dq hc hns ho hys
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, Hf, Hfo, Hfd, Hm, Hys⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMetaPz_own p c hc C pg [(o, 4096)] m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hprev, hpgx, hdur, hfs⟩ := Hf
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    $$ Hci Hown with ⟨Hown, %Hok⟩
  have hD : BDur a ⟨m, bs, 0, 0, .idle⟩ := Hok.1 hfs
  have hbl : bs.length = m.size := hD.1.1
  have hPk := ((bDur_poison_iff hph).1 hD).2
  have hRc := hPk.1
  have h3 := refImg_hwm hRc
  have hXl := hRc.len
  have hXnl := hPk.2.1
  have hsz : 12288 ≤ m.size := by
    have := Nat.mul_le_mul_right 4096 h3
    have : a.cur.hwm * 4096 ≤ m.lo := hPk.2.2.2.2.2.2.2.1
    have : m.lo ≤ m.size := hD.1.2.2.1
    omega
  have hp2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  rw [hcur] at h3 hXl
  have hpl : pg.length = 4096 := by rw [← hpgx]; exact bytesAt_length' _ _ _ (by omega)
  have hyl : ys.length = 4096 := by
    have := congrArg List.length hys; simp only [List.length_map] at this
    rw [this, hpl]
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  have hin : ∀ r ∈ [(o, ys)], r.1 + r.2.length ≤ m.size := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; show o + ys.length ≤ _; omega
  ihave HR : bRanges p [(o, ys)] $$ [Hys]
  · iapply (bRanges_single p o ys).2; iexact Hys
  icases (bRanges_os p [(o, ys)]).1 $$ HR with ⟨HR, HG⟩
  rw [hdq]
  imod ranges_agree c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    (DFrac.own (1 : Qp).half) [(o, ys)] (fun r hr => by show _ ≤ bs.length; rw [hbl]; exact hin r hr)
    $$ Hci Hown HR with ⟨Hown, HR, %hag⟩
  have hys' : ys = (bs.drop o).take 4096 := by
    have := hag (o, ys) List.mem_cons_self; rw [hyl] at this; exact this
  ihave HR : bRanges p [(o, ys)] $$ [HR HG]
  · iapply (bRanges_os p [(o, ys)]).2; rw [hdq]; iframe
  have hw : ∀ k < 4096, (bs[4096 * pzSlot a.cur + k]?).map Prod.fst =
      some (xb a.xprev (4096 * pzSlot a.cur + k)) := by
    intro k hk
    have h1 : (bs[o + k]?).map Prod.fst = pg[k]? := by
      rw [← hys, List.getElem?_map, hys', List.getElem?_take, if_pos hk, List.getElem?_drop]
    have hxb : o + k < a.xprev.length := by
      have := Nat.mul_le_mul_right 4096 h3; omega
    rw [hcur, ← ho, h1, ← hpgx, ← ho, bytesAt_getElem? _ _ _ _ hk]
    exact (xb_some _ _ hxb).symm
  let a' : BAbs := ⟨C.setSlot (pzSlot C) pg, C.setSlot (pzSlot C) pg, a.xprev, a.xprev, .idle⟩
  have hni : a.phase ≠ .init := by rw [hph]; intro h; cases h
  have hpr : syncPrem (GF := GF) p a a' m bs [(o, ys)] := by
    intro c' hc'
    rw [hc] at hc'; cases hc'
    refine ⟨List.pairwise_singleton _ _, hin, ?_, ?_, ?_⟩
    · intro b hb _ _
      by_cases hL : o ≤ b ∧ b < o + 4096
      · left; exact ⟨(o, ys), List.mem_cons_self, by show o ≤ b ∧ b < o + ys.length; omega⟩
      · right
        have hb' : b < bs.length := by omega
        refine ⟨bs[b], List.getElem?_eq_getElem hb', ?_⟩
        refine hdur b bs[b] (List.getElem?_eq_getElem hb') fun r hr => ?_
        simp only [List.mem_singleton] at hr; subst hr; omega
    · intro hD'
      have h := bDur_sync_poison a hph m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD')
        (by simpa using hw)
      rw [hcur, hpgx] at h
      exact (bDur_idle_iff rfl).2 ((bDur_idle_iff rfl).1 h)
    · exact bR_cur c.cg a a' (by show treeData (C.setSlot _ _) = _; rw [treeData_setSlot, hcur])
        (by show (C.setSlot _ _).txid = _; rw [setSlot_txid, hcur]) (by rw [hprev, hcur]) rfl hni
        (by intro h; cases h)
  ihave HW : bWShare p a m bs $$ [Hown Ha]
  · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
  iapply fdatasync.wp_H0 h db f fd p a a' m bs [(o, ys)] dqf dq hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, -, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  obtain ⟨-, -, -, hsy⟩ := hm
  obtain ⟨rfl, rfl⟩ := hsy (Or.inl (by rw [hc]; exact fun h => nomatch h))
  rw [bWShare_some hc]
  icases HW with ⟨Hown, Ha, -⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  isplitr
  · ipureintro; exact he
  iexists m.synced, ys.map (fun x => durB x.1)
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc (C.setSlot (pzSlot C) pg) [] m.synced (bs.map (fun x => durB x.1)) a'
      ⟨rfl, rfl, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  isplitl [HR]
  · simp only [rDur, List.map_cons, List.map_nil]
    iapply (bRanges_single p o _).1 $$ HR
  ipureintro
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.map_map]; rfl

/-- **`fdatasync.wp_R` in crash mode, committing the file's create entry** (#88 ask 2, `Open`'s sync):
over `fdatasync.wp_H` (`fdatasync.spec`), with `osCreatedAtO p.ino xo`; on success also
`osCommittedO xo`. -/
theorem fdatasync.wp_RC (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (C : CommitSt) (L : List (Nat × Nat)) (m : OsMeta)
      (S : List Nat) (g : Nat → List w8) (dqf dq : DFrac) (c : CsN) (xo : Option Nat),
    p.cs = some c → bNsOk p →
    (p.cs ≠ none → S.Nodup ∧ (∀ s ∈ S, (g s).length = 4096 ∧ 4096 * (s + 1) ≤ m.size) ∧
      ∀ r ∈ L, ∀ k, r.1 ≤ k → k < r.1 + r.2 → k < m.size → k / 4096 ∈ S) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗ osCreatedAtO (GF := GF) p.ino xo ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bMeta p C L m ∗ [∗list] s ∈ S, osSlot p s (g s) }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ([∗list] s ∈ S, osSlot p s (g s)) ∗
        ((⌜err = interface.nil⌝ ∗ ∃ m' : OsMeta, bMeta p C [] m' ∗ osCommittedO (GF := GF) xo ∗
            ⌜m'.size = m.size ∧ m'.maps = m.maps ∧
              (p.cs ≠ none → m'.lo = m'.size ∧ m'.hi = m'.size)⌝) ∨
         (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ bMeta p C L m)) }} := by
  intro db f fd p C L m S g dqf dq c xo hc hns hcr
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, #Hcr, Hf, Hfo, Hfd, Hm, HS⟩ HΦ
  icases slots_ranges p g S $$ HS with ⟨%R, HR, %hR⟩
  have hsm : p.cs ≠ none := by rw [hc]; exact fun h => nomatch h
  obtain ⟨hnd, hsl, hcov⟩ := hcr hsm
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMeta_own p c hc C L m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hdur, hfs, hxs⟩ := Hf
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    $$ Hci Hown with ⟨Hown, %Hok⟩
  have hbl : bs.length = m.size := (Hok.1 hfs).1.1
  have hpr : syncPrem (GF := GF) p a a m bs R := by
    intro c' hc'
    rw [hc] at hc'; cases hc'
    refine ⟨slotRel_disj g S R hR hnd (fun s hs => Nat.le_of_eq (hsl s hs).1), ?_, ?_, ?_, ⟨.rfl, .rfl⟩⟩
    · intro r hr
      obtain ⟨s, hs, hrel⟩ := slotRel_mem g S R hR r hr
      have := slotRel_len hrel; rw [(hsl s hs).1] at this
      have h2 := (hsl s hs).2
      rw [hrel.1, this]; omega
    · intro b hb _ _
      by_cases hL : ∃ r ∈ L, r.1 ≤ b ∧ b < r.1 + r.2
      · left
        obtain ⟨r0, hr0, k1, k2⟩ := hL
        have hs := hcov r0 hr0 b k1 k2 hb
        obtain ⟨r', hr', hrel⟩ := slotRel_memS g S R hR _ hs
        refine ⟨r', hr', ?_⟩
        have := slotRel_len hrel; rw [(hsl _ hs).1] at this
        unfold rIn; rw [hrel.1, this]; omega
      · right
        have hb' : b < bs.length := by omega
        refine ⟨bs[b], List.getElem?_eq_getElem hb', ?_⟩
        refine hdur b bs[b] (List.getElem?_eq_getElem hb') fun r hr => ?_
        apply Classical.byContradiction; intro hn
        exact hL ⟨r, hr, by omega, by omega⟩
    · intro hD
      exact bDur_sync_idle a hph m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD)
  ihave HW : bWShare p a m bs $$ [Hown Ha]
  · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
  iapply fdatasync.wp_H h db f fd p a a m bs R dqf dq xo hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  icases Hr with (⟨%he, %m', %R', HW, HR, HC, %hm⟩ | ⟨%he, -, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  obtain ⟨-, -, hRR, hsy⟩ := hm
  obtain ⟨rfl, rfl⟩ := hsy (Or.inl hsm)
  rw [bWShare_some hc]
  icases HW with ⟨Hown, Ha, -⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  isplitl [HR]
  · iapply ranges_slots p g S (rDur R) (slotRel_same g S R _ hR hRR) $$ HR
  ileft
  isplitr
  · ipureintro; exact he
  iexists m.synced
  iframe HC
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc C [] m.synced (bs.map (fun x => durB x.1)) a
      ⟨hph, hcur, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  ipureintro; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **`fdatasync.wp_Pz` committing the file's create entry** (#88 ask 2, `Open`'s sync): over
`fdatasync.wp_H` (`fdatasync.spec`), with `osCreatedAtO p.ino xo`; also `osCommittedO xo`. -/
theorem fdatasync.wp_PzC (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (C : CommitSt) (pg : List w8) (m : OsMeta)
      (o : Nat) (ys : List ByteG) (dqf dq : DFrac) (xo : Option Nat),
    p.cs = some c → bNsOk p → o = 4096 * pzSlot C → ys.map Prod.fst = pg →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗ osCreatedAtO (GF := GF) p.ino xo ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bMetaPz p C pg [(o, 4096)] m ∗ bBytes p o (DFrac.own 1) ys }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
        ∃ (m' : OsMeta) (ys' : List ByteG), bMeta p (C.setSlot (pzSlot C) pg) [] m' ∗ osCommittedO (GF := GF) xo ∗
          bBytes p o (DFrac.own 1) ys' ∗
          ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ ys'.map Prod.fst = ys.map Prod.fst⌝ }} := by
  intro db f fd p c C pg m o ys dqf dq xo hc hns ho hys
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, #Hcr, Hf, Hfo, Hfd, Hm, Hys⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMetaPz_own p c hc C pg [(o, 4096)] m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hprev, hpgx, hdur, hfs⟩ := Hf
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    $$ Hci Hown with ⟨Hown, %Hok⟩
  have hD : BDur a ⟨m, bs, 0, 0, .idle⟩ := Hok.1 hfs
  have hbl : bs.length = m.size := hD.1.1
  have hPk := ((bDur_poison_iff hph).1 hD).2
  have hRc := hPk.1
  have h3 := refImg_hwm hRc
  have hXl := hRc.len
  have hXnl := hPk.2.1
  have hsz : 12288 ≤ m.size := by
    have := Nat.mul_le_mul_right 4096 h3
    have : a.cur.hwm * 4096 ≤ m.lo := hPk.2.2.2.2.2.2.2.1
    have : m.lo ≤ m.size := hD.1.2.2.1
    omega
  have hp2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  rw [hcur] at h3 hXl
  have hpl : pg.length = 4096 := by rw [← hpgx]; exact bytesAt_length' _ _ _ (by omega)
  have hyl : ys.length = 4096 := by
    have := congrArg List.length hys; simp only [List.length_map] at this
    rw [this, hpl]
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  have hin : ∀ r ∈ [(o, ys)], r.1 + r.2.length ≤ m.size := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; show o + ys.length ≤ _; omega
  ihave HR : bRanges p [(o, ys)] $$ [Hys]
  · iapply (bRanges_single p o ys).2; iexact Hys
  icases (bRanges_os p [(o, ys)]).1 $$ HR with ⟨HR, HG⟩
  rw [hdq]
  imod ranges_agree c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    (DFrac.own (1 : Qp).half) [(o, ys)] (fun r hr => by show _ ≤ bs.length; rw [hbl]; exact hin r hr)
    $$ Hci Hown HR with ⟨Hown, HR, %hag⟩
  have hys' : ys = (bs.drop o).take 4096 := by
    have := hag (o, ys) List.mem_cons_self; rw [hyl] at this; exact this
  ihave HR : bRanges p [(o, ys)] $$ [HR HG]
  · iapply (bRanges_os p [(o, ys)]).2; rw [hdq]; iframe
  have hw : ∀ k < 4096, (bs[4096 * pzSlot a.cur + k]?).map Prod.fst =
      some (xb a.xprev (4096 * pzSlot a.cur + k)) := by
    intro k hk
    have h1 : (bs[o + k]?).map Prod.fst = pg[k]? := by
      rw [← hys, List.getElem?_map, hys', List.getElem?_take, if_pos hk, List.getElem?_drop]
    have hxb : o + k < a.xprev.length := by
      have := Nat.mul_le_mul_right 4096 h3; omega
    rw [hcur, ← ho, h1, ← hpgx, ← ho, bytesAt_getElem? _ _ _ _ hk]
    exact (xb_some _ _ hxb).symm
  let a' : BAbs := ⟨C.setSlot (pzSlot C) pg, C.setSlot (pzSlot C) pg, a.xprev, a.xprev, .idle⟩
  have hni : a.phase ≠ .init := by rw [hph]; intro h; cases h
  have hpr : syncPrem (GF := GF) p a a' m bs [(o, ys)] := by
    intro c' hc'
    rw [hc] at hc'; cases hc'
    refine ⟨List.pairwise_singleton _ _, hin, ?_, ?_, ?_⟩
    · intro b hb _ _
      by_cases hL : o ≤ b ∧ b < o + 4096
      · left; exact ⟨(o, ys), List.mem_cons_self, by show o ≤ b ∧ b < o + ys.length; omega⟩
      · right
        have hb' : b < bs.length := by omega
        refine ⟨bs[b], List.getElem?_eq_getElem hb', ?_⟩
        refine hdur b bs[b] (List.getElem?_eq_getElem hb') fun r hr => ?_
        simp only [List.mem_singleton] at hr; subst hr; omega
    · intro hD'
      have h := bDur_sync_poison a hph m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD')
        (by simpa using hw)
      rw [hcur, hpgx] at h
      exact (bDur_idle_iff rfl).2 ((bDur_idle_iff rfl).1 h)
    · exact bR_cur c.cg a a' (by show treeData (C.setSlot _ _) = _; rw [treeData_setSlot, hcur])
        (by show (C.setSlot _ _).txid = _; rw [setSlot_txid, hcur]) (by rw [hprev, hcur]) rfl hni
        (by intro h; cases h)
  ihave HW : bWShare p a m bs $$ [Hown Ha]
  · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
  iapply fdatasync.wp_H h db f fd p a a' m bs [(o, ys)] dqf dq xo hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  icases Hr with (⟨%he, %m', %R', HW, HR, HC, %hm⟩ | ⟨%he, -, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  obtain ⟨-, -, -, hsy⟩ := hm
  obtain ⟨rfl, rfl⟩ := hsy (Or.inl (by rw [hc]; exact fun h => nomatch h))
  rw [bWShare_some hc]
  icases HW with ⟨Hown, Ha, -⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  isplitr
  · ipureintro; exact he
  iexists m.synced, ys.map (fun x => durB x.1)
  iframe HC
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc (C.setSlot (pzSlot C) pg) [] m.synced (bs.map (fun x => durB x.1)) a'
      ⟨rfl, rfl, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  isplitl [HR]
  · simp only [rDur, List.map_cons, List.map_nil]
    iapply (bRanges_single p o _).1 $$ HR
  ipureintro
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.map_map]; rfl

end uses

end bbolt
end EtcdGrove
end Perennial
