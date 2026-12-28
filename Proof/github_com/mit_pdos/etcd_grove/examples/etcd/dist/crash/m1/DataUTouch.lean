/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: `TouchDirAll(cfg.DataDir)` at a first start, over the boot-stage data store (`DataU.lean`).**
Go (fork `ffcd2bf6e`): `bootstrap.go:63` calls `fileutil.TouchDirAll(cfg.Logger, cfg.DataDir)`
(`client/pkg/fileutil/fileutil.go:49-84`). The data directory exists (code holds its path, a root), so the call is
`TouchDirAll.spec`'s `.dir jd` case: `Exist` answers `true`, the parent's `syncDir`, then the probe
`IsDirWriteable(dd)` (`:36-45`) writes and removes `dd/.touch`. The probe runs on the data directory's claim that holds
`.touch` (`DirCl.touchN`), code's half with the store's half lent per step (`dataProbeLendDU`, the old
`dataProbeLendD` of `robust/BtFTouch.lean` on the archive `d4-hsc-integ`, without the overlay). A step writes only
`.touch` and keeps the `first` body's crash facts (`dataTouchD_stepU`). On an error (`fileutil.go:61, :84`) the claim is
back at its new history (`.touch` nothing or the probe file), so the store is given back on both arms.

Defs tier: lemmas; the Go call's theorem is `DataUTouchD.lean`'s. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataTouchM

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

/-! ## The pure carries of a probe step on the data directory's claim -/

/-! ## The store opened at `first` -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **Code's copy of the store's pin at the row's sub-row** (`dataSnapInvCU`'s pin, persistent): once the row names
`member/snap`, the pin set; nothing before. What excludes `bootstrapSnapshot`'s window (`dataPinQU`) at an accessor. -/
def dataPinCU (g : DataGU) (ms : DataSub) : IProp GF :=
  if DataSub.snapMade ms then iprop(∃ γk : GName, dataPin g.γps γk) else iprop(True)

instance dataPinCU_persistent (g : DataGU) (ms : DataSub) : Persistent (dataPinCU (GF := GF) g ms) := by
  unfold dataPinCU; split <;> infer_instance

theorem dataSnapInvCU_pinCU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (ms : DataSub) :
    dataSnapInvCU (GF := GF) c img g ms ⊢ dataPinCU g ms := by
  unfold dataSnapInvCU dataPinCU
  rcases DataSub.snapMade ms with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro -; ipureintro; trivial
  · iintro ⟨-, %γk, #Hp, -⟩; iexists γk; iexact Hp

theorem dataPinCU_made (g : DataGU) (ms : DataSub) (h : DataSub.snapMade ms = true) :
    dataPinCU (GF := GF) g ms ⊢ ∃ γk : GName, dataPin g.γps γk := by
  unfold dataPinCU; rw [h]; exact .rfl

theorem dataSubRowFU_true (ms : DataSub) : dataSubRowFU (GF := GF) true ms ⊢ ⌜DataSub.snapMade ms = true⌝ := by
  unfold dataSubRowFU; simp only [↓reduceIte]
  iintro ⟨%h, -⟩; ipureintro; exact h

theorem dataSnapsWU_true (c : DataN) (g : DataG) (m : Bool) : dataSnapsWU (GF := GF) c g true m ⊢ dataPinQU g.γps := by
  unfold dataSnapsWU; simp only [↓reduceIte]; exact .rfl

theorem dataSnapsWU_false (c : DataN) (g : DataG) (m : Bool) : dataSnapsWU (GF := GF) c g false m ⊣⊢ dataSnapsB c g m := by
  unfold dataSnapsWU; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem dataSnapAuthWU_false (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub) :
    dataSnapAuthWU (GF := GF) c img false ms ⊣⊢ dataSnapAuthU c img ms := by
  unfold dataSnapAuthWU; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem dataDbFirstFU_falseE (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : dataDbFirstFU (GF := GF) false c g blank jd cd ms n Dd ⊣⊢ dataDbFirst c g blank ms n Dd := by
  rw [dataDbFirstFU_false]; exact .rfl

instance dataSnapInvCU_persistentT (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (ms : DataSub) :
    Persistent (dataSnapInvCU (GF := GF) c img g ms) := by
  unfold dataSnapInvCU; split <;> infer_instance

theorem dataSnapInvCU_eq (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) {ms ms' : DataSub}
    (h : DataSub.snapMade ms = DataSub.snapMade ms') :
    dataSnapInvCU (GF := GF) c img g ms ⊢ dataSnapInvCU c img g ms' := by
  unfold dataSnapInvCU; rw [h]

theorem dataCallCU_take (g : DataGU) (c : DataNU) (ms : DataSub) :
    dataCallCU (GF := GF) g c ms ⊢ ∃ q : Qp, osCallPerm (callKey g.R c.dd) q ∗
      (osCallPerm (callKey g.R c.dd) q -∗ dataCallCU g c ms) := by
  unfold dataCallCU
  rcases DataSub.snapMade ms with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro H; iexists 1; iframe H; iintro H; iexact H
  · iintro ⟨%q, H⟩; iexists q; iframe H; iintro H; iexists q; iexact H

/-- The spine arm's view is at `.run false`: code's view at `first` refutes it. -/
theorem dataFirstLeftU_view (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (Jv iv : Ino) :
    dataFirstLeftU (GF := GF) c img g d ∗ dataView g.toG (.first, Jv, iv) ⊢ False := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %Dd0, -, -, -, -, -, -, -, ⟨%J, %i0, Hv⟩, -⟩, H2⟩
  icases dataView_agree g.toG _ _ $$ Hv H2 with %hv
  simp at hv

/-- **The store at `first`, opened at a step, with code's row, closed at any new row**: `notCrashed` refutes the
crashed side, code's view at `first` refutes `opened`, `moved` and the spine arm, and code's pin (`dataPinCU`) or the
row's sub-row refutes `bootstrapSnapshot`'s window (`w = true`: its body holds a quarter of the unset pin, and its
row names `member/snap`). The body's halves of the claims and of the row state, its `db` row (`dataDbFirst`), the
snapshot directory's pin and authority, the commit bound and the crash facts, at code's row `x`; closed at new claims
`cd'`, a new sub-row `ms'` and a new commit bound `n'`, out of the window. -/
theorem dataFirstAccDU2 (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (E : CoPset)
    (hE : ↑dataN ⊆ E) (Jv iv : Ino) (x : Ino × DirCl × DataSub × backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ dataPinCU g x.2.2.1 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗ ghostVar g.γdr (1 : Qp).half x ={E, E \ ↑dataN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half x ∗
      ∃ (blank : Bool) (n : Nat) (a : DataAbs),
        ⌜dataGoneTie x.1 x.2.1 x.2.2.1 n a ∧ dataLeftHA x.1 x.2.1 x.2.2.1 n blank ∧ dataMsTie x.1 x.2.1 x.2.2.1 ∧
          (DataSub.snapMade x.2.2.1 = true → dataMkDur x.1 x.2.1 x.2.2.1 n) ∧
          (c.dd, x.1) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ ∗
        x.2.1.own x.1 (1 : Qp).half ∗ dataSubRowA false (1 : Qp).half (1 : Qp).half x.2.2.1 ∗ osCommitLb n ∗
        ghostVar g.γdr (1 : Qp).half x ∗ dataDbFirst (c.toN g.R) g.toG blank x.2.2.1 n x.2.2.2 ∗
        dataSnapsB (c.toN g.R) g.toG (DataSub.snapMade x.2.2.1) ∗ dataSnapAuthU c img x.2.2.1 ∗
        (∀ (cd' : DirCl) (ms' : DataSub) (n' : Nat),
          ⌜dataGoneTie x.1 cd' ms' n' a ∧ dataLeftHA x.1 cd' ms' n' blank ∧ dataMsTie x.1 cd' ms' ∧
            (DataSub.snapMade ms' = true → dataMkDur x.1 cd' ms' n')⌝ -∗
          cd'.own x.1 (1 : Qp).half -∗ dataSubRowA false (1 : Qp).half (1 : Qp).half ms' -∗ osCommitLb n' -∗
          ghostVar g.γdr (1 : Qp).half (x.1, cd', ms', x.2.2.2) -∗
          dataDbFirst (c.toN g.R) g.toG blank ms' n' x.2.2.2 -∗ dataSnapsB (c.toN g.R) g.toG (DataSub.snapMade ms') -∗
          dataSnapAuthU c img ms' ={E \ ↑dataN, E}=∗ True) := by
  iintro #Hs #Hpin Hnc Hvw Hx
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  rcases ph with _ | _ | _ | _ | _ | _ | _
  rotate_left
  · -- opened
    simp only [dataBodyU]
    icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩ |
      ⟨%jd, %jm, %js, %hd, %hm, %hs, %n, %i0, %D, %Dl, %Dc, -, -, -, -, -, -, -, -, -, Hop, -⟩)
    · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
      · iunfold dataDbOpened at Hop; iexfalso; iexact Hop
      · iunfold dataDbOpened at Hop; iexfalso; iexact Hop
      · iunfold dataDbOpened at Hop
        icases Hop with ⟨-, %γo, -, -, -, -, -, %J, Hv⟩
        icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
        simp at hv
    · -- (D3-17) the open over the spine: the same view
      iunfold dataDbOpened at Hop
      icases Hop with ⟨-, %γo, -, -, -, -, -, %J, Hv⟩
      icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
      simp at hv
  · -- moved
    simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, -, -, -, Hnv, -⟩
    iunfold dataDbNameV at Hnv
    icases Hnv with ⟨-, Hv⟩
    icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
    simp at hv
  · simp only [dataBodyU]; iexfalso; iexact Hb
  · simp only [dataBodyU]; iexfalso; iexact Hb
  · simp only [dataBodyU]; iexfalso; iexact Hb
  · simp only [dataBodyU]; iexfalso; iexact Hb
  -- first
  simp only [dataBodyU]
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdbf, Hsnaps, Hauth, Hwin⟩ | HL)
  rotate_left
  · iexfalso; iapply dataFirstLeftU_view c img g d Jv iv
    iframe HL Hvw
  obtain ⟨ha, hft, hgone, hmk⟩ := htie
  rcases w with _ | _
  rotate_left
  · -- the window: its row names `member/snap`, so code's pin is set, against the body's quarter of the unset pin
    iunfold dataDirsFU at Hdirs
    icases Hdirs with ⟨-, -, Hsr, -, Hdr, -⟩
    icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
    subst hxe
    ihave %hsm := dataSubRowFU_true ms $$ Hsr
    icases dataPinCU_made g ms hsm $$ Hpin with ⟨%γk, Hp⟩
    ihave Hq := dataSnapsWU_true (c.toN g.R) g.toG _ $$ Hsnaps
    iexfalso
    iapply dataPinQU_pinned g.γps γk
    iframe Hp Hq
  ihave Hdirs := (dataDirsFU_false (c.toN g.R) g.toG blank jd cd ms n Dd).1 $$ Hdirs
  ihave Hdbf := (dataDbFirstFU_falseE (c.toN g.R) g.toG blank jd cd ms n Dd).1 $$ Hdbf
  ihave Hsnaps := (dataSnapsWU_false (c.toN g.R) g.toG _).1 $$ Hsnaps
  ihave Hauth := (dataSnapAuthWU_false c img ms).1 $$ Hauth
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL⟩ := hdirs
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst hxe
  imodintro
  iframe Hnc Hvw Hx
  iexists blank, n, a
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hmk rfl, hR, hcl, hlen⟩
  iframe Hcd Hsr Hcn Hdr Hdbf Hsnaps Hauth
  iintro %cd' %ms' %n' %hp Hcd Hsr #Hcn' Hdr Hdbf Hsnaps Hauth
  obtain ⟨hg', hL', hmt', hmk'⟩ := hp
  iapply Hclose
  inext
  ileft
  iunfold dataRepU
  iexists d
  iframe Hw
  iunfold dataRestU
  isplitr
  · ipureintro; exact hok
  iframe Hrm
  iexists DataPh.first
  simp only [dataBodyU]
  ileft
  iexists blank, jd, cd', ms', n', Dd, a, false
  isplitr
  · ipureintro; exact ⟨ha, hft, hg', fun _ => hmk'⟩
  isplitl [Hcd Hsr Hcn' Hdr]
  · iapply (dataDirsFU_false (c.toN g.R) g.toG blank jd cd' ms' n' Dd).2
    iunfold dataDirs
    isplitr
    · ipureintro; exact ⟨hR, hrw, hcl, hlen, hL'⟩
    iframe Hcd Hsr Hcn' Hdr
    ipureintro; exact hmt'
  isplitl [Hdbf]
  · iapply (dataDbFirstFU_falseE (c.toN g.R) g.toG blank jd cd' ms' n' Dd).2; iexact Hdbf
  isplitl [Hsnaps]
  · iapply (dataSnapsWU_false (c.toN g.R) g.toG _).2; iexact Hsnaps
  isplitl [Hauth]
  · iapply (dataSnapAuthWU_false c img ms').2; iexact Hauth
  iexact Hwin

end iris

end Skel
end etcd_dist
end EtcdGrove
end Perennial
