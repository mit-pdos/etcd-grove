/- Lean-first (no Rocq counterpart).

# The crash-mode first start's step 7: `removeBackendDurably`'s lent unlink from the slot (hNS H7, T4 rev. 4)

(`notes/n3/h7-composition-plan.md` §2, row 7; composition draft §8.2 (a′).) N3's `removeBackendDurably.spec` takes
code's half `q := ½` of the snapshot directory's claim `(js, .except [])` and an `osAUnc` lending the other half
`r := ½` for the unlink. The lender is the slot's data row, before the backend's move (`.first false false false`):
* `dataKeepF_rmLend`: the row (later) against code's half of its state ghost `γdr`, naming the snapshot directory's
  history `hsc`: the row's half of the claim, out at `hsc` without `osSharedInv` (the update's mask has no `osShN`),
  a wand putting the unlink's outcome back (`rmOutH`, at any `blank`: case (C) reaches step 7 at `blank = false`, N3
  rev. 6) and both halves of `γdr` with it, and one putting the claim back unchanged (the abort). Code's `γc` refutes
  the row's `dbOpenF` arm (the open is later).
* `bootFirstK_rmAU`: the `osAUnc` itself, the slot opened inside (`srvKeepN ⊆ osAuMask`), its `Q` code's halves at
  the outcome.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.E.BootFirstKWal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

theorem srvKeepN_sub_osAuMask : (↑srvKeepN : CoPset) ⊆ osAuMask := fun p hp =>
  (Iris.Std.LawfulSet.mem_diff.1 (srvKeepN_sub_walAuMask p hp)).1

section row
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, step 7, T4 rev. 4) **The row's half of the snapshot directory's claim, lent for N3's unlink**: the row
(later) and code's half of `γdr` at `(jd, cd, some (jm, cm, some (js, hsc)), Dd)` agree, so the row's half of
`(js, .except [])` is at `hsc`; it is given out (the row's `dbOpenF` arm refuted by code's `γc`), with a wand taking
the unlink's outcome back (the row's claim at `rmOutH`, at any `blank`, both halves of `γdr` updated) and one taking
the claim back unchanged. -/
theorem dataKeepF_rmLend (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (jd jm js i : Ino)
    (cd cm : DirCl) (hsc : NamesH) (Dd : bbolt.Data) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      ▷ dataKeepF h dd blank false γc γo γoq γk γdr -∗
      ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) -∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      ◇ (osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗
        ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ∗
        dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
        ((∀ o, osNames js (.except []) (DFrac.own (1 : Qp).half) (rmOutH js i hsc o) -∗
            ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ==∗
            ▷ dataKeepF h dd blank false γc γo γoq γk γdr ∗
            ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, rmOutH js i hsc o)) : DataSub), Dd)) ∧
          (osNames js (.except []) (DFrac.own (1 : Qp).half) hsc -∗ ▷ dataKeepF h dd blank false γc γo γoq γk γdr))))) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hrow Hx0 Hc
  unfold dataKeepF
  imod later_exists_except0 $$ Hrow with ⟨%jd', Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%cd', Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%ms, Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%n, Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%Dd', Hrow⟩
  icases Hrow with ⟨>%hp, Hcd, Hms, Hn, >Hdr, Hdb⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hx0 Hdr with %heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rw [dataSubRow_false]
  simp only [dataSubClaims, dataDbRow]
  icases Hms with ⟨Hcm, >Hsr⟩
  ihave Hdb := later_or.1 $$ Hdb
  icases Hdb with (Hdb | Hop)
  rotate_left
  · icases Hop with ⟨-, Hop⟩
    unfold dbOpenF
    imod later_exists_except0 $$ Hop with ⟨%i0, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%D, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%KB, Hop⟩
    icases Hop with ⟨-, -, -, -, >Hc', -⟩
    iexfalso
    ihave %Hv := dghostVar_valid_2 γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  imodintro
  iframe Hsr Hx0 Hc
  isplit
  · iintro %o Hsr Hx0
    imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (js, rmOutH js i hsc o)) : DataSub), Dd)) γdr _ _
      $$ Hx0 Hdr with ⟨Hx0, Hdr⟩
    imodintro
    isplitr [Hx0]
    rotate_left
    · iexact Hx0
    inext
    iexists jd, cd, some (jm, cm, some (js, rmOutH js i hsc o)), n, Dd
    rw [dataSubRow_false]
    simp only [dataSubClaims, dataDbRow]
    iframe Hcd Hcm Hsr Hn Hdr
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, dataLeftH_rmOut jd cd jm cm js i hsc n blank o hp.2.2.2.2⟩
    ileft
    icases Hdb with ⟨%hok, Hdb, Hk⟩
    iframe Hk
    isplitr
    · ipureintro; exact dbDurOk_rmOut js i hsc n o hok
    iapply dbKeepF_rmOut js i hsc n blank Dd o
    iexact Hdb
  · iintro Hsr
    inext
    iexists jd, cd, some (jm, cm, some (js, hsc)), n, Dd
    rw [dataSubRow_false]
    simp only [dataSubClaims, dataDbRow]
    iframe Hcd Hcm Hsr Hn Hdr
    isplitr
    · ipureintro; exact hp
    ileft
    iexact Hdb

/-- `valAfter` of a name depends on the kept set only at the entries writing it. -/
theorem valAfter_congr_writes (h : NamesH) (j : Ino) (K K' : Nat → Prop) (b : GoString)
    (hK : ∀ xe ∈ h.ents, xe.2.1.op.Writes j b → (K xe.1 ↔ K' xe.1)) : h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have e : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) :=
    List.filter_congr (fun xe hxe => by
      by_cases hw : xe.2.1.op.Writes j b
      · simp only [hK xe hxe hw]
      · simp only [hw, and_false])
  rw [e]

/-- A coherent claim below a committed `n` has its `db` writes below `n`. -/
theorem dbWritesBelow_of_next (js : Ino) (hs : NamesH) (n : Nat) (hcoh : HistCoh hs js (.except []))
    (hnx : hs.next ≤ n) : dbWritesBelow js hs n := fun xe hxe _ => by
  have := hcoh.1 xe hxe; omega

/-- (hNS H7, step 7's F3, T4 rev. 4) **`blank := false` from code's half of `γdr`**, inside a slot open (no
`osSharedInv`: the row's claim is code's by `γdr`): code's `hsc` has no `db`, is coherent (`HistCoh`, read by code off
its own half) and its `db` writes below a committed `n'` (`dbWritesBelow`); the row (later) at any `blank` goes to `blank = false` at the bound `max n n'`
with a fresh `db` row at `∅`, both halves of `γdr` at `∅`. Code's `γc` refutes the row's `dbOpenF` arm. -/
theorem dataKeepF_blankOffG (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (jd jm js : Ino)
    (cd cm : DirCl) (hsc : NamesH) (Dd : bbolt.Data) (n' : Nat) (E : CoPset)
    (hcoh : HistCoh hsc js (.except [])) (hdb : hsc.cur !! go!"db" = none) (hwb : dbWritesBelow js hsc n') :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      ▷ dataKeepF h dd blank false γc γo γoq γk γdr -∗ osCommitLb n' -∗
      ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) -∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ={E}=∗
      ▷ dataKeepF h dd false false γc γo γoq γk γdr ∗
      ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), (∅ : bbolt.Data)) ∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT))) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hrow #Hn' Hx0 Hc
  unfold dataKeepF
  imod later_exists_except0 $$ Hrow with ⟨%jd', Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%cd', Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%ms, Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%n, Hrow⟩
  imod later_exists_except0 $$ Hrow with ⟨%Dd', Hrow⟩
  icases Hrow with ⟨>%hp, Hcd, Hms, Hn, >Hdr, Hdb⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hx0 Hdr with %heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  simp only [dataDbRow]
  ihave Hdb := later_or.1 $$ Hdb
  icases Hdb with (Hdb | Hop)
  rotate_left
  · icases Hop with ⟨-, Hop⟩
    unfold dbOpenF
    imod later_exists_except0 $$ Hop with ⟨%i0, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%D, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%KB, Hop⟩
    icases Hop with ⟨-, -, -, -, >Hc', -⟩
    iexfalso
    ihave %Hv := dghostVar_valid_2 γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), (∅ : bbolt.Data))) γdr _ _
    $$ Hx0 Hdr with ⟨Hx0, Hdr⟩
  have hall : dbWritesBelow js hsc (max n n') := fun xe hxe hw =>
    Nat.lt_of_lt_of_le (hwb xe hxe hw) (Nat.le_max_right n n')
  have hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hsc.ents → y < max n n' → K y) →
      hsc.valAfter js K go!"db" = none := by
    intro K hK
    rw [valAfter_congr_writes hsc js K (fun _ => True) _
      (fun xe hxe hw => ⟨fun _ => trivial, fun _ => hK xe.1 xe.2.1 xe.2.2 hxe (hall xe hxe hw)⟩),
      hcoh.2 _ (fun _ _ => trivial) _ (by simp [NameSet.Mem]), hdb]
  imod dbKeepF_blankOff js hsc (max n n') hnone with Hdb'
  imodintro
  iframe Hc
  isplitr [Hx0]
  rotate_left
  · iexact Hx0
  inext
  icases Hdb with ⟨-, -, Hk⟩
  iexists jd, cd, some (jm, cm, some (js, hsc)), max n n', ∅
  simp only [dataDbRow]
  iframe Hcd Hms Hdr
  isplitr
  · ipureintro
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      dataLeftH_blankOff jd cd _ n _ blank (Nat.le_max_left n n') hp.2.2.2.2⟩
  isplitr [Hdb' Hk]
  · rcases Nat.le_total n n' with hle | hle
    · rw [Nat.max_eq_right hle]; iexact Hn'
    · rw [Nat.max_eq_left hle]; iexact Hn
  ileft
  iframe Hdb' Hk
  ipureintro; left; exact hall

end row

section au
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, step 7, plan §2 row 7; T4 rev. 4) **N3's lent unlink from the slot**: before the backend's move, code's
phase half, its half of `γdr` at `(jd, cd, some (jm, cm, some (js, hsc)), Dd)` and its `γc` (pending) give the
`osAUnc` of `removeBackendDurably.spec` at `r := ½` of `(js, .except [])` at `hsc`: the slot opened inside
(`osAuMask`), the row's half of the claim lent (`dataKeepF_rmLend`), the unlink's outcome put back in the row, and
code's resources back in `Q`, `γdr` at the outcome. -/
theorem bootFirstK_rmAU (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (jd jm js i : Ino) (cd cm : DirCl) (hsc : NamesH) (Dd : bbolt.Data) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) -∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      osAUnc (L := hG.goose_localGS) (osNames js (.except []) (DFrac.own (1 : Qp).half) hsc)
        (rmFileOutN js (.except []) go!"db" i hsc (DFrac.own (1 : Qp).half))
        (fun o => iprop(srvKeepPh γph (1 : Qp).half (.first false false false) ∗
          ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, rmOutH js i hsc o)) : DataSub), Dd) ∗
          dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT))) := by
  iintro #Hinv Hph Hx0 Hc
  iapply osAUnc_coiter _ _ _
    (iprop(srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT))) osAuMask $$ [] [Hph Hx0 Hc]
  rotate_left
  · iframe Hph Hx0 Hc
  iintro !> ⟨Hph, Hx0, Hc⟩
  unfold osAUncPre
  iintro Hnc
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp (hkr kp (srvKPayEq_refl kp)) osAuMask srvKeepN_sub_osAuMask
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  -- the row's file-system instance is the program's (`HasExt`'s `sem_eq`)
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩ := h
  have hS := hamb.symm.trans has.sem_eq
  clear hamb
  subst hS
  let hL : WalH GF := ⟨⟨_, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩
  imod dataKeepF_rmLend hL dd blank kp.γc kp.γo kp.γoq kp.γk kp.γdr jd jm js i cd cm hsc Dd $$ Hdk Hx0 Hc
    with ⟨Hsr, Hx0, Hc, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  iframe Hsr Hnc
  isplit
  · iintro Hsr
    icases Hback with ⟨-, Hab⟩
    imod Hclose with -
    ihave Hdk := Hab $$ Hsr
    imod Hcl $$ %blank Hrow Hdk with -
    imodintro
    dsimp only
    iframe Hph Hx0 Hc
  · iintro %o Ho
    icases Hback with ⟨Hco, -⟩
    imod Hclose with -
    ihave Hsr := rmFileOutN_claim js i hsc (DFrac.own (1 : Qp).half) o $$ Ho
    imod Hco $$ %o Hsr Hx0 with ⟨Hdk, Hx0⟩
    imod Hcl $$ %blank Hrow Hdk with -
    imodintro
    dsimp only
    iframe Hph Hx0 Hc

/-- (hNS H7, steps 7-8, plan §2.1 rows 7-8; T4 rev. 4) **After N3's unlink: `blank := false` and the WAL row lent for
`Discard`'s first update**, in one slot open (the lend needs the row at `blank = false`, which only this open knows):
the data row by `dataKeepF_blankOffG` (code's `γdr` half at the unlink's outcome, `db` gone and committed at `n'`), the
WAL row by `walNoSaveR_blankOff` and then lent at code's state `(i, o)` (`walRow_lend`): code gets `γw`'s half at the
lend, half of the token, a copy of the lend's invariant (at its own handle `kp.h`: the lend reads only the area) and half
of the lend's state ghost `γs` at `(i, o)`. -/
theorem srvKeepFirst_blankOffLend (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (jd jm js : Ino) (cd cm : DirCl) (hsc : NamesH) (Dd : bbolt.Data) (n' : Nat) (i : Nat) (o : Option WalDur)
    (E : CoPset) (hE : ↑srvKeepN ⊆ E)
    (hcoh : HistCoh hsc js (.except [])) (hdb : hsc.cur !! go!"db" = none) (hwb : dbWritesBelow js hsc n') :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) -∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗ osCommitLb n' -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), (∅ : bbolt.Data)) ∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
      ∃ γl γs, ghostVar kp.γw (1 : Qp).half (WalRowSt.lent γl) ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗
        inv walLentN (walLentI kp.h γl γs) ∗ ghostVar γs (1 : Qp).half (i, o) := by
  iintro #Hinv Hph Hnc Hx0 Hc #Hn' Hw
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp (hkr kp (srvKPayEq_refl kp)) E hE
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  obtain ⟨hha, -⟩ := hh
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩ := h
  have hS := hamb.symm.trans has.sem_eq
  clear hamb
  subst hS
  let hL : WalH GF := ⟨⟨_, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩
  imod dataKeepF_blankOffG hL dd blank kp.γc kp.γo kp.γoq kp.γk kp.γdr jd jm js cd cm hsc Dd n' (E \ ↑srvKeepN)
    hcoh hdb hwb $$ Hdk Hn' Hx0 Hc with ⟨Hdk, Hx0, Hc⟩
  iunfold walNoSaveR at Hrow
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨Hdd, Hrow⟩
  icases Hrow with (Hown | Hlent)
  rotate_left
  · icases Hlent with ⟨-, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γl, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γs, Hlent⟩
    icases Hlent with ⟨-, >Hw1⟩
    iexfalso
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    cases Heq
  imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
  imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
  icases Hown with ⟨Hf, >Hw1⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
  cases Heq
  ihave Hci : ▷ walLentCI hL i o $$ [Hf]
  · inext; iapply walNoSaveF0I_CI; iexact Hf
  icases Hci with >Hci
  imod walRow_lend hL kp.γw i o (E \ ↑srvKeepN) $$ Hci Hw1 Hw with ⟨%γl, %γs, HF, Hw1, Hw2, Ht, #Hli, Hs⟩
  imod Hcl $$ %false [Hdd HF Hw1] Hdk with -
  · inext
    iunfold walNoSaveR
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    iframe Hdd
    iright
    isplitr
    · ipureintro; trivial
    iexists γl, γs
    iframe HF Hw1
  imodintro
  iframe Hnc Hph Hx0 Hc
  iexists γl, γs
  iframe Hw2 Ht Hs
  rw [← walLentI_toWalA (h1 := hL) hha]
  iexact Hli

/-- (hNS H7, step 12's lend, composition draft §12.2) **The WAL row lent for `Create`'s rename where no Discard ran**
(case (A): no WAL, `o = none`; case (C) with `Exist = false`: an unnamed blank, the view's `d.named = false`): at
code's state `(i, o)` the row's `walNoSaveF0I`'s second arm (a named blank, `blank = true`) is refuted by `o`, so the
row is at `blank = false` and is lent (`walRow_lend`), in a slot open before the backend's move. Code gets `γw`'s half
at the lend, half of the token, the lend's invariant at its handle `kp.h` and half of `γs` at `(i, o)`. -/
theorem srvKeepFirst_lendF0 (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (i : Nat) (o : Option WalDur) (ho : ∀ d, o = some d → d.named = false) (E : CoPset) (hE : ↑srvKeepN ⊆ E) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ∃ γl γs, ghostVar kp.γw (1 : Qp).half (WalRowSt.lent γl) ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗
        inv walLentN (walLentI kp.h γl γs) ∗ ghostVar γs (1 : Qp).half (i, o) := by
  iintro #Hinv Hph Hnc Hw
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp (hkr kp (srvKPayEq_refl kp)) E hE
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  obtain ⟨hha, -⟩ := hh
  iunfold walNoSaveR at Hrow
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨Hdd, Hrow⟩
  icases Hrow with (Hown | Hlent)
  rotate_left
  · icases Hlent with ⟨-, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γl, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γs, Hlent⟩
    icases Hlent with ⟨-, >Hw1⟩
    iexfalso
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    cases Heq
  imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
  imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
  icases Hown with ⟨Hf, >Hw1⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
  cases Heq
  ihave Hb : ▷ (⌜blank = false⌝ ∗ walLentCI h i o) $$ [Hf]
  · inext
    iunfold walNoSaveF0I at Hf
    icases Hf with ⟨Hd, %hd, Hc, Harm⟩
    isplitr [Hd Hc]
    · icases Harm with (%ha | ⟨%ha, -⟩ | %ha)
      · ipureintro; exact ha.2
      · exfalso
        obtain ⟨hs, -, hn⟩ := ha
        obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.1 hs
        have h1 := hn d rfl
        rw [ho d rfl] at h1
        cases h1
      · ipureintro; exact ha
    iunfold walLentCI
    iframe Hd Hc
    ipureintro; exact hd
  icases Hb with ⟨>%hb, >Hci⟩
  subst hb
  imod walRow_lend h kp.γw i o (E \ ↑srvKeepN) $$ Hci Hw1 Hw with ⟨%γl, %γs, HF, Hw1, Hw2, Ht, #Hli, Hs⟩
  imod Hcl $$ %false [Hdd HF Hw1] Hdk with -
  · inext
    iunfold walNoSaveR
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    iframe Hdd
    iright
    isplitr
    · ipureintro; trivial
    iexists γl, γs
    iframe HF Hw1
  imodintro
  iframe Hnc Hph
  iexists γl, γs
  iframe Hw2 Ht Hs
  rw [← walLentI_toWalA hha]
  iexact Hli

end au

section step5
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- (hNS H7, step 5, plan §2 row 5; G2) **`wal.Exist(cfg.WALDir())` on a first start, the slot read**: at the slot's
WAL area `a` (`kp`'s) and code's state `(i, o)` of the WAL row (code's half of `γw`), `Exist`'s crash-aware update is
the slot's (`bootFirstK_existAU`, committed unchanged); the answer `b` is tied to `o`: `false` only on `ExistFalseOk o`,
and (G2) `false` on `o = none`, since the file system does not fail on the WAL directory (`FsNoErrAt a.dir`, from the
area's I/O set: `a.cov`, `a.sat`, `a.satL`, the directory by path `hpath`, `a.fits`, as `bootFs.walExist_law_holds`).
The area's pieces, the phase half and `γw`'s half come back. -/
theorem bootFirstK_step5
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkp : ∀ ph, kr ph kp)
    (a : WalA GF) (hka : kp.h.toWalA = a) (hin : WalFs.InArea a.r a.dir go!"wal") (hpath : a.Sio.path a.dir)
    (qp : Qp) (i : Nat) (o : Option WalDur) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        (letI := a.ext; letI := a.semOk; letI := a.has
         iprop(WalFs.walAreaOk (W := a.W) walCodec walSrvMr a.R a.jr a.r ∗ osPathS a.R a.r (DFrac.own qp) a.jr ∗
          WalFs.walAreaRes (W := a.W) a.jr ∗ osCallPerm (callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok (W := a.W))) ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #a.dir))
    {{ (b : Bool), RET #b;
        (letI := a.ext; letI := a.semOk; letI := a.has
         iprop(osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes (W := a.W) a.jr ∗ osCallPerm (callKey a.R a.r) 1 ∗
          WalFs.walUnlockedTok (W := a.W))) ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗ ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) ∗
        ⌜(b = false → wal.ExistFalseOk o) ∧ (o = none → b = false)⌝ }} := by
  have hne : @Fs.FsNoErrAt a.ext a.dir :=
    ⟨⟨a.Sio, a.cov, a.sat, a.satL, fun p hp => hp ▸ hpath⟩,
      ⟨by have := a.fits.1; omega, a.fits.2⟩⟩
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iintro %Φ ⟨#Hpkg, ⟨#Hok, Hp, Hres, Hperm, Hu⟩, #Hinv, Hph, Hw⟩ HΦ
  ihave Hau := bootFirstK_existAU γ id dd γd Kb Kbc kr γph γt kp hkp a hka i o $$ Hinv Hph Hw
  wp_apply (@hEx a.ext a.semOk a.has a.W a.R a.jr a.r a.dir go!"wal" qp
      (fun o' => iprop(⌜o' = o⌝ ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o))) i hin hnm)
    $$ [Hp Hres Hperm Hu Hau] as %b ⟨Hp, Hres, Hperm, Hu, %o', ⟨%ho, Hph, Hw⟩, %hf, %hn⟩
  · iframe; iframe #
  subst ho
  iapply HΦ
  iframe Hp Hres Hperm Hu Hph Hw
  ipureintro
  exact ⟨hf, fun h0 => hn h0 hne⟩

end step5

section step7
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, step 7, plan §2 row 7; G-S7c (a), coordinator-E #84 7551321537) **`removeBackendDurably(cfg)` on a first
start, both arms**: code's half of the snapshot directory's claim at `hsc` (step 3's final history) and of `γdr` naming
it, `db` absent or a file (`hdbf`, from step 3's `bootSnapDb`), and a committed `n0` below which every write of `db` in
`hsc` lies (`hwb`: from the contract's `dataJsTouchOnly` when `bootstrapSnapshot` found the directory, at any `n0`; from
its post's C1 (a) bound when it made it). With no file-system error on the backend's paths (`hne`) the call returns
`nil`, and code holds its half of the outcome's claim `hs'`, `γdr` naming it, with `db` gone, coherent, and its `db`
writes below a committed `n'`: what `srvKeepFirst_blankOffLend` (F3 and the WAL row's lend) takes.
* `db` absent: N3's `none` arm, no `Fsync` and no bound (`bootstrap.go:290-292`); `hs' := hsc`, `n' := n0`.
* `db` a file `i`: N3's lent unlink, served from the slot (`bootFirstK_rmAU`); `hs' := rmOutH js i hsc o`, and N3's
  bound `n` (`o = some (x, s)`, `x < n`) gives `n' := n`. -/
theorem bootFirstK_step7 (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Roots) (dq : DFrac) (qc : Qp)
    (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (jd jm js : Ino) (cd cm : DirCl) (hsc : NamesH) (Dd : bbolt.Data) (n0 : Nat)
    (hdbf : hsc.cur !! go!"db" = none ∨ ∃ i, hsc.cur !! go!"db" = some (.file i))
    (hwb : dbWritesBelow js hsc n0) (hne : FsNoErrOn (backendPathsOf cfg.DataDir'))
    (hfit : Fs.DirFits cfg.DataDir') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        osInv ∗ osSharedInv R ∗ osPathS R (config.snapDirOf cfg.DataDir') dq js ∗
        osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗
        osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ∗
        dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ osCommitLb n0 }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = interface.nil⌝ ∗ fmtErrorOkOrNil err ∗
        osPathS R (config.snapDirOf cfg.DataDir') dq js ∗ osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
        ∃ (hs' : NamesH) (n' : Nat), osNames js (.except []) (DFrac.own (1 : Qp).half) hs' ∗
          ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs')) : DataSub), Dd) ∗ osCommitLb n' ∗
          ⌜HistCoh hs' js (.except []) ∧ hs'.cur !! go!"db" = none ∧ dbWritesBelow js hs' n'⌝ }} := by
  have hmem : (NameSet.except []).Mem go!"db" := by simp [NameSet.Mem]
  iintro %Φ ⟨#Hpkg, #Hz, #Hos, #Hsi, Hp, Hperm, Hn, #Hinv, Hph, Hx0, Hc, #Hn0⟩ HΦ
  iapply wp_fupd
  rcases hdbf with hdb | ⟨i, hi⟩
  · wp_apply (hRm cfg R js (.except []) dq qc (1 : Qp).half (1 : Qp).half hsc (fun _ => iprop(True)) hmem
        (Qp.half_add_half 1) hfit) $$ [Hp Hperm Hn] as %err ⟨Hz', Hp, Hperm, %herr, Hpost⟩
    · iframe Hz Hos Hsi Hp Hperm Hn
      ileft; ipureintro; exact hdb
    have he : err = interface.nil := herr.resolve_right (fun h => h hne)
    icases Hpost with (⟨-, Hn⟩ | ⟨%i, %o, %hi, -, -, -⟩)
    rotate_left
    · rw [hdb] at hi; cases hi
    imod osNames_histCoh R js (.except []) _ hsc CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh⟩
    imodintro
    iapply HΦ
    iframe Hz' Hp Hperm Hph Hc
    isplitr
    · ipureintro; exact he
    iexists hsc, n0
    iframe Hn Hx0 Hn0
    ipureintro; exact ⟨hcoh, hdb, hwb⟩
  · ihave Hau := bootFirstK_rmAU γ id dd γd Kb Kbc kr γph γt kp hkr jd jm js i cd cm hsc Dd $$ Hinv Hph Hx0 Hc
    wp_apply (hRm cfg R js (.except []) dq qc (1 : Qp).half (1 : Qp).half hsc _ hmem
        (Qp.half_add_half 1) hfit) $$ [Hp Hperm Hn Hau] as %err ⟨Hz', Hp, Hperm, %herr, Hpost⟩
    · iframe Hz Hos Hsi Hp Hperm Hn
      iright; iexists i; iframe Hau; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun h => h hne)
    icases Hpost with (⟨%h0, -⟩ | ⟨%i', %o, %hi', ⟨Hph, Hx0, Hc⟩, Hout, Hb⟩)
    · rw [hi] at h0; cases h0
    rw [hi] at hi'
    cases hi'
    ihave Hb := Hb $$ %hne
    icases Hb with ⟨%n, #Hn, %ho⟩
    obtain ⟨x, s, rfl, hx⟩ := ho
    ihave Hn' := rmFileOutN_claim js i hsc _ _ $$ Hout
    imod osNames_histCoh R js (.except []) _ _ CoPset.subseteq_top $$ Hsi Hn' with ⟨Hn', %hcoh⟩
    imodintro
    iapply HΦ
    iframe Hz' Hp Hperm Hph Hc
    isplitr
    · ipureintro; exact he
    iexists rmOutH js i hsc (some (x, s)), n
    iframe Hn' Hx0 Hn
    ipureintro
    refine ⟨hcoh, ?_, dbWritesBelow_of_next js _ n hcoh ?_⟩
    · simp only [rmOutH, NamesH.log]
      rw [restrictN_lookup _ _ _ hmem]
      exact GMap.lookup_delete_eq _ _
    · simp only [rmOutH, NamesH.log, NamesH.next, List.getLast?_append, List.getLast?_singleton]
      simp; omega

end step7

end EtcdGrove
end Perennial
