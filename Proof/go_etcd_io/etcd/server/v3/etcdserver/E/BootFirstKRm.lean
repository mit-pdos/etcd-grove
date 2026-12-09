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
theorem dataKeepF_rmLend (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γk γdr : GName) (jd jm js i : Ino)
    (cd cm : DirCl) (hsc : NamesH) (Dd : bbolt.Data) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      ▷ dataKeepF h dd blank false γc γo γk γdr -∗
      ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) -∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      ◇ (osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗
        ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ∗
        dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
        ((∀ o, osNames js (.except []) (DFrac.own (1 : Qp).half) (rmOutH js i hsc o) -∗
            ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ==∗
            ▷ dataKeepF h dd blank false γc γo γk γdr ∗
            ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, rmOutH js i hsc o)) : DataSub), Dd)) ∧
          (osNames js (.except []) (DFrac.own (1 : Qp).half) hsc -∗ ▷ dataKeepF h dd blank false γc γo γk γdr))))) := by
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
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp hkr osAuMask srvKeepN_sub_osAuMask
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  -- the row's file-system instance is the program's (`HasExt`'s `sem_eq`)
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩ := h
  have hS := hamb.symm.trans has.sem_eq
  clear hamb
  subst hS
  let hL : WalH GF := ⟨⟨_, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩
  imod dataKeepF_rmLend hL dd blank kp.γc kp.γo kp.γk kp.γdr jd jm js i cd cm hsc Dd $$ Hdk Hx0 Hc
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

end au

end EtcdGrove
end Perennial
