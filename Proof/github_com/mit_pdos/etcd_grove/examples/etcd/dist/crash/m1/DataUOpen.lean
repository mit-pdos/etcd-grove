/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: the boot-stage data store (`DataU.lean`) opened at `first` with a closing at new rows, and
the snapshot directory's borrow for `removeBackendDurably` (D2).** The first start's row `(jd, cd, ms, Dd)` is held
half by the body (`dataDirs`) and half by code (`dataCodeFxU`); a step that changes the claims or the sub-row (a split
of a directory's claims at a name, `TouchDirAll(member)`'s `mkdir`, `bootstrapSnapshot`'s) opens the store with code's
half of the row state (`dataFirstAccDU2`) and closes it at the new row with the crash facts carried.

`dataSnapBorrowU`: code's side at a row naming `member/snap` (`DataSub.snapMade`) lends the snapshot directory's path
(`bootstrap.go:242`'s `cfg.SnapDir()`, `config.snapDirOf`), a share of its call permission, code's half of the claim on
`member/snap/db` and code's halves of the row state and of `γk`, what `removeBackendDurably` (`bootstrap.go:302-320`)
runs on; the give-back rebuilds code's side at the row whose `db` claim and data are the call's.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUTouch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

/-! ## The pure carries of `member`'s claims changed to the same (`DirCl.Same` at `jm`) -/

/-! ## The store opened at `first`, closed at a new row -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem dataDbClaimCU_some (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    dataDbClaimCU (GF := GF) (some (jm, cm, some (js, hs))) ⊣⊢
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs := .rfl

theorem dataCallCU_eq (g : DataGU) (c : DataNU) {ms ms' : DataSub}
    (h : DataSub.snapMade ms = DataSub.snapMade ms') : dataCallCU (GF := GF) g c ms ⊢ dataCallCU g c ms' := by
  unfold dataCallCU; rw [h]

theorem dataMTouchU_ss (jm : Ino) (cm : DirCl) (ss ss' : Option (Ino × NamesH)) :
    dataMTouchU (GF := GF) (some (jm, cm, ss)) ⊢ dataMTouchU (some (jm, cm, ss')) := .rfl

theorem dataRowCU_made (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) (Dd : backend.Data) :
    dataRowCU (GF := GF) ((jd, cd, some (jm, cm, some (js, hs)), Dd) : Ino × DirCl × DataSub × backend.Data) ⊣⊢
      ∃ (h1 hd h2 hm : NamesH), ⌜cd = DirCl.split go!"member" h1 hd ∧ cm = DirCl.split go!"snap" h2 hm ∧
          hd.cur !! go!".touch" = none ∧ hm.cur !! go!".touch" = none⌝ ∗
        osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
        osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗ osSpineDur jd [go!"member", go!"snap"] js := .rfl

/-- The paths to `member` and `member/snap` at a durable spine, discarded (as `dataSnapPathU`). -/
theorem spinePathsU (R : Roots) (dd : GoString) (dq : DFrac) (jd js : Ino) (hr : (dd, jd) ∈ R) :
    ⊢ osPathS (GF := GF) R dd dq jd -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      osPathS R dd dq jd ∗ ∃ jm : Ino, osPathS R (child dd go!"member") DFrac.discard jm ∗
        osPathS R (child (child dd go!"member") go!"snap") DFrac.discard js := by
  simp only [osSpineDur_cons, osSpineDur_nil]
  iintro Hp Hs
  iunfold osPathS at Hp
  icases Hp with ⟨%r, %j0, %cs, %hp, Hsp⟩
  have hR := hp.1
  isplitl [Hsp]
  · iunfold osPathS; iexists r, j0, cs; iframe Hsp; ipureintro; exact hp
  icases Hs with ⟨%h1, %J1, #Hn1, %hc1, -, %h2, %J2, #Hn2, %hc2, -, %he⟩
  subst he
  ihave Hd : osPathS R dd DFrac.discard jd $$ []
  · unfold osPathS
    iexists dd, jd, []
    rw [osSpine_nil]
    ipureintro
    exact ⟨⟨hR, hr, by simp, by simp [joinPath]⟩, rfl⟩
  ihave #Hm := Fs.osPathS_child R dd go!"member" DFrac.discard jd J1 h1 (by unfold NameOk; decide) hc1 $$ Hd Hn1
  ihave Hsn := Fs.osPathS_child R (child dd go!"member") go!"snap" DFrac.discard J1 J2 h2
    (by unfold NameOk; decide) hc2 $$ Hm Hn2
  iexists J1
  iframe Hm Hsn

/-- **The snapshot directory, borrowed from code's side** (D2's `removeBackendDurably` in the `dataDirs` arm, at a
row naming `member/snap`, `bootstrap.go:302-320`; option (a), 2026-12-11): code's side at a made row holds the durable
spine `member/snap`, so the snapshot directory's path is discarded (`spinePathsU`, from the root's), with a share of
the call permission moved down the spine, code's half of the claim on `db`, code's halves of the row state and of
`γk`, and code's commit bound past its logged unlinks. The store is opened once, only to read the root and the path's
shape. The give-back takes the claim on `db` at any new history `hs'` and the row's data at any `Dd'` (the call's
outcome), with code's row state there and a commit bound past its unlinks, and rebuilds code's side at that row. -/
theorem dataSnapBorrowU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (js, hs))) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ dataCodeFxU c img g x ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ (cd' cm' : DirCl) (qc : Qp), ⌜∀ h, cd' ≠ DirCl.whole h⌝ ∗
        osPathS g.R (config.snapDirOf c.dd) DFrac.discard js ∗
        osCallPerm (callKey g.R (config.snapDirOf c.dd)) qc ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        ghostVar g.γdr (1 : Qp).half ((x.1, cd', some (jm, cm', some (js, hs)), x.2.2.2) :
          Ino × DirCl × DataSub × backend.Data) ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        (∃ nc : Nat, osCommitLb nc ∗ ⌜dataJsTouchOrRmBelow ((x.1, cd', some (jm, cm', some (js, hs)), x.2.2.2) :
          Ino × DirCl × DataSub × backend.Data) nc⌝) ∗
        (∀ (hs' : NamesH) (Dd' : backend.Data),
          osPathS g.R (config.snapDirOf c.dd) DFrac.discard js -∗
          osCallPerm (callKey g.R (config.snapDirOf c.dd)) qc -∗
          osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs' -∗
          ghostVar g.γdr (1 : Qp).half ((x.1, cd', some (jm, cm', some (js, hs')), Dd') :
            Ino × DirCl × DataSub × backend.Data) -∗
          dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗
          (∃ nc : Nat, osCommitLb nc ∗ ⌜dataJsTouchOrRmBelow ((x.1, cd', some (jm, cm', some (js, hs')), Dd') :
            Ino × DirCl × DataSub × backend.Data) nc⌝) -∗
          dataCodeFxU c img g ((x.1, cd', some (jm, cm', some (js, hs')), Dd') :
            Ino × DirCl × DataSub × backend.Data)) := by
  iintro #Hs Hnc Hc
  obtain ⟨jx, cd, ms, Dd⟩ := x
  dsimp only at hx
  subst hx
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hxx, Hnc0, Hdr, Hrc, Hdbc, HtD, HtM, #Hsic⟩
  obtain ⟨hjd, hmt⟩ := hxx
  dsimp only at hjd hmt
  subst jx
  ihave #Hpin := dataSnapInvCU_pinCU c img g _ $$ Hsic
  -- the root and the path's shape, read from the body
  imod dataFirstAccDU2 c img g γd ⊤ CoPset.subseteq_top Jv iv
    ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
    $$ Hs Hpin Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  have ⟨hgone, hL, hmt', hmk, hR, hcl, hlen⟩ := hp
  imod Hback $$ %cd %(some (jm, cm, some (js, hs))) %n %(And.intro hgone (And.intro hL (And.intro hmt' hmk)))
    Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  icases (dataRowCU_made jd cd jm cm js hs Dd).1 $$ Hrc with ⟨%h1, %hd, %h2, %hm, %he, Hd, Hm, #Hsp⟩
  have hcl' := bootSnap.cleanAbs_of_cleanAbsPath hcl
  rw [config.snapDirOf_cleanAbs hcl']
  icases spinePathsU g.R c.dd (DFrac.own 1) jd js hR $$ Hp Hsp with ⟨Hp, %jm', #HpM, #HpS⟩
  icases dataCallCU_take g c _ $$ Hcp with ⟨%q, Hcp, Hcpb⟩
  icases (Fs.osCallPerm_halves (callKey g.R c.dd) q).1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd _ $$ Hp Hcp1 with ⟨Hp, Hcp1⟩
  icases Fs.osCallPerm_child g.R (child c.dd go!"member") go!"snap" _ jm' _ $$ HpM Hcp1 with ⟨-, Hcp1⟩
  icases Hnc0 with ⟨%nc, #Hlb, %hjs⟩
  imodintro
  iframe Hnc
  iexists cd, cm, q.half
  isplitr; · ipureintro; intro h0 e0; rw [he.1] at e0; cases e0
  iframe HpS Hcp1 Hdr Hk
  isplitl [Hdbc]
  · iapply (dataDbClaimCU_some jm cm js hs).1; iexact Hdbc
  isplitr
  · iexists nc; iframe Hlb; ipureintro; exact hjs
  iintro %hs' %Dd' - Hcp1 Hdbc Hdr Hk Hnc'
  icases Fs.osCallPerm_unchild g.R (child c.dd go!"member") go!"snap" _ jm' _ $$ HpM Hcp1 with ⟨-, Hcp1⟩
  icases Fs.osCallPerm_unchild g.R c.dd go!"member" _ jd _ $$ Hp Hcp1 with ⟨Hp, Hcp1⟩
  ihave Hcp := (Fs.osCallPerm_halves (callKey g.R c.dd) q).2 $$ [Hcp1 Hcp2]
  · iframe Hcp1 Hcp2
  ihave Hcp := Hcpb $$ Hcp
  iunfold dataCodeFxU
  iexists jd, Jv, iv
  iframe Hvw Hp Hk Hdr Hnc'
  isplitl [Hcp]
  · iapply dataCallCU_eq g c (ms := some (jm, cm, some (js, hs))) (ms' := some (jm, cm, some (js, hs'))) rfl
    iexact Hcp
  isplitr
  · ipureintro; exact ⟨rfl, dataMsTie_hs hmt⟩
  isplitl [Hd Hm]
  · iapply (dataRowCU_made jd cd jm cm js hs' Dd').2
    iexists h1, hd, h2, hm
    iframe Hd Hm Hsp
    ipureintro; exact he
  isplitl [Hdbc]
  · iapply (dataDbClaimCU_some jm cm js hs').2; iexact Hdbc
  iframe HtD
  isplitl [HtM]
  · iapply dataMTouchU_ss jm cm (some (js, hs)) (some (js, hs')); iexact HtM
  iapply dataSnapInvCU_eq c img g (ms := some (jm, cm, some (js, hs))) (ms' := some (jm, cm, some (js, hs'))) rfl
    $$ Hsic

end iris

end Skel
end etcd_dist
end EtcdGrove
end Perennial
