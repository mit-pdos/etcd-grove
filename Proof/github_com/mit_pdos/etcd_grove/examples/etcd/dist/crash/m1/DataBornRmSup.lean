/- Lean-first (no Rocq counterpart).

**The born store's floor raise at the snapshot's sync** (I-S, I-B, I-W; ledger "rmOpt's store side", data-r5 lead 7):
the store side of `SrvLent.rmOpt` at `restartDMB`. At the running view with no install in flight (code's half at
`BornPh.run u`), the cap's receipt at the running backend's pin at `a` (what the snapshot's KV sync gives,
`srvKVSyncedAt_cap`) raises the take ceiling to `max u a` and the floor to `a` (`floorCeilB_mono`, `floorCeilB_raise`);
the removal facts below `a` then follow from the WAL's commit bound at `a` (`□ WLb a`, codex-1's `Cb`, consumed after
`SaveSnap`), `WLb` downward closed.

Defs tier: lemmas; no proof of a Go function.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section rmSup
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-S, I-W) **The removal facts below `a`** from the floor's lower bound at `a` and the WAL's commit bound at `a`
(`WLb` downward closed): `rmLiveB` at every `j < a` (`rmAt j ≤ a`). -/
theorem rmTB_below (γf : GName) (WLb : Nat → IProp GF) (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (a : Nat) :
    monoNatLbOwn (GF := GF) γf a ⊢ □ (□ WLb a -∗ ∀ j : w64, ⌜uint.nat j < a⌝ -∗ rmTB γf WLb j) := by
  iintro #Hf
  iintro !> #Hw %j %hj
  iunfold rmTB
  ileft
  iunfold rmLiveB
  isplitl
  · iintro !>
    iapply (hW (rmAt j) a (rmAt_le_of_lt hj)) $$ Hw
  · iapply monoNatLbOwn_le (uint.nat j) (Nat.le_of_lt hj) $$ Hf

/-- I-S. The registered output of sync. A detached writer is allowed
to return a retirement receipt instead of advancing the current cap. -/
def runCapB [HeapGS .hasLC GF] (owner : Option GName) (γc : GName) (a : Nat) : IProp GF :=
  match owner with
  | none => monoNatLbOwn γc a
  | some ρ => iprop(srvRetired ρ ∨ monoNatLbOwn γc a)

instance runCapB_persistent [HeapGS .hasLC GF] (owner : Option GName) (γc : GName) (a : Nat) :
    Persistent (runCapB (GF := GF) owner γc a) := by
  cases owner <;> simp only [runCapB] <;> infer_instance

private theorem runCapB_read (L : GooseLocalGS GF) (g : DataGB) (opened : Ino) (γt : GName) (i : Ino)
    (p : Option Nat) (γc : GName) (owner : Option GName) (a : Nat) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩;
    runFileB (GF := GF) g opened γt i p γc owner ∗ runCapB owner γc a ⊢
      runFileB g opened γt i p γc owner ∗ monoNatLbOwn γc a := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  cases owner with
  | none => exact .rfl
  | some ρ =>
    simp only [runFileB, runCapB]
    iintro ⟨⟨Hl, Hp⟩, H⟩
    icases H with (#Hr | #Hlb)
    · iunfold srvLive at Hl
      iunfold srvRetired at Hr
      ihave %he := dghostVar_agree ρ false (DFrac.own 1) true DFrac.discard $$ Hl Hr
      exact absurd he (by decide)
    iframe Hl Hp Hlb

/-- The directory-sync receipt keeps the selected owner live across
the file replacement, so a delayed sync still justifies advancing the
floor. No directory token is needed by SaveSnap. -/
private theorem runCapB_window (c : DataNU) (L : GooseLocalGS GF) (γf : GName)
    (g : DataGB) (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (rn : Option Nat) (V : Option Data) (r : GName × Ino × Option Nat × GName) (owner : Option GName) (a : Nat) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    let W := runDbWindowB c L γf g R WLb J old hs none rn V r owner
    W ∗ runCapB owner r.2.2.2 a ⊢ W ∗ monoNatLbOwn r.2.2.2 a := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro W
  simp only [W, runDbWindowB]
  iintro ⟨(⟨Hi, Hdb, Hf, Ht⟩ | ⟨%ρ, %hok, Hp⟩), Hcap⟩
  · icases runCapB_read L g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner a $$ [$Hf $Hcap] with ⟨Hf, Hlb⟩
    iframe Hlb
    ileft; iframe Hi Hdb Hf Ht
  obtain ⟨rfl, hrn⟩ := hok
  isimp only [runCapB] at Hcap
  icases Hcap with (#Hret | Hlb)
  · isimp only [runPendingB, runDefragB, runMovedPinB] at Hp
    icases Hp with ⟨%B, %cur, %x, %e, %D, %gd, %qo, %qg, %qs, -, -, -, ⟨-, -, Hlive, -⟩, -⟩
    iunfold srvLive at Hlive
    iunfold srvRetired at Hret
    ihave %he := dghostVar_agree ρ false (DFrac.own 1) true DFrac.discard $$ Hlive Hret
    exact absurd he (by decide)
  iframe Hlb
  iright; iexists ρ
  iframe Hp
  ipureintro; exact ⟨rfl, hrn⟩

/-- (I-S, I-B; see the module docstring) **The floor raise at the running view**: from the representation, code's
half of the view at `BornPh.run u r` and the cap's receipt at `a` for the running backend's pin `r` (the view names it,
ledger "the running backend's pin in the view": the arm's cap is `r.2.2.2`), the representation back with the view at
`BornPh.run (max u a) r`, the floor's lower bound at `a` (the right disjunct of `srvSnapSd γsd γf a`, the restart mode's
`Own`), and the removal facts below `a` given the WAL's commit bound at `a`. -/
theorem bornRunRep_rmRaise (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (u a : Nat)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName) (key : Option GName := none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb (defrag := key) ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner key) ∗ runCapB owner r.2.2.2 a ∗
      □ (⌜0 < a⌝ → floorNz γf) ⊢ |==>
      (dataRepB c eqD L g γd γf WLb (defrag := key) ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none (max u a) r false owner key) ∗
        monoNatLbOwn γf a ∗ □ (□ WLb a -∗ ∀ j : w64, ⌜uint.nat j < a⌝ -∗ rmTB γf WLb j)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #Hlb, #Hnz⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  let K : IProp GF := match key with
    | none => iprop(emp)
    | some k => runKeyB k (BornPh.running none none u r false owner key)
  ihave Hb : iprop(K ∗ dataBodyB c eqD L γf g WLb n d (.running none none u r false owner key) key.isSome) $$ [Hb]
  · cases key
    · isplitr; · iempintro
      iExactEq Hb; rfl
    iExactEq Hb; rfl
  icases Hb with ⟨Hkey, Hb⟩
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Hmr, Hsc, Htail⟩, #Hsn, #Hfl⟩
  have hr : r.2.2.2 = γc := by rw [hf.2.2.2.2.1]
  rw [hr]
  let D := match key with
    | none => iprop(runDbB c L g R WLb js i0 hs none d.ren (renImageB d.ren d.snaps) ∗ commitLbOr L nl ∗
         runFileB g r.2.1 γt i0 d.prov γc owner ∗ Robust.dataPinK g.γS (γk, γl, γh) ∗ runTokenB γt owner)
    | some _ => iprop(runDbWindowB c L γf g R WLb js i0 hs none d.ren (renImageB d.ren d.snaps)
         (γt, r.2.1, d.prov, γc) owner ∗ commitLbOr L nl ∗ Robust.dataPinK g.γS (γk, γl, γh))
  ihave ⟨Hdb, #Hcap, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩ :
      iprop(D ∗ monoNatLbOwn γc a ∗ token γk ∗ £ 1 ∗ £ 1 ∗ £ 1 ∗ runLendB c L g R none d.ren ∗
        floorCeilB γf γc u ∗ dataRootCB c L R ∗
        (∃ pv : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half pv)) $$ [Htail]
  · cases key <;> isimp only [Option.isSome] at Htail
    · icases Htail with ⟨Hdbn, Hnl, Hpk, Hps, Htok, Hrest⟩
      icases runCapB_read L g r.2.1 γt i0 d.prov γc owner a $$ [$Hpk $Hlb] with ⟨Hpk, Hcap⟩
      isimp only [D]
      iframe Hdbn Hnl Hpk Hps Htok Hcap Hrest
    icases Htail with ⟨Hw, Hnl, Hps, Hrest⟩
    icases runCapB_window c L γf g R WLb js i0 hs d.ren (renImageB d.ren d.snaps)
      (γt, r.2.1, d.prov, γc) owner a $$ [$Hw $Hlb] with ⟨Hw, Hcap⟩
    isimp only [D]
    iframe Hw Hnl Hps Hcap Hrest
  ihave Hfr := floorCeilB_mono γf γc u (max u a) (Nat.le_max_left u a) $$ Hfr
  imod floorCeilB_raise γf γc (max u a) a (Nat.le_max_right u a) $$ Hfr Hcap Hnz with ⟨Hfr, #Hf⟩
  ihave #Hrm := rmTB_below γf WLb hW a $$ Hf
  imod ghostVar_update_halves (BornPh.running none none (max u a) r false owner key) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv Hf Hrm
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running none none (max u a) r false owner key)
  iframe Hv'
  isplitl [Htr]
  · cases key <;> iExactEq Htr <;> rfl
  ihave Hb : dataBodyB c eqD L γf g WLb n d (.running none none (max u a) r false owner key) key.isSome
      $$ [Hcd Htd Hcm Hmr Hsc Hdb Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot]
  · isimp only [dataBodyB]
    iframe Hsn Hfl
    isplitr
    · ipureintro; exact ⟨hpr.1, hpr.2.1, (fun j h => by cases h), hpr.2.2.2⟩
    iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc
    isplitr; · ipureintro; exact hf
    cases key <;> isimp only [Option.isSome] <;> isimp only [D] at Hdb
    · icases Hdb with ⟨Hdbn, Hnl, Hpk, Hps, Htok⟩
      iframe Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
    icases Hdb with ⟨Hw, Hnl, Hps⟩
    iframe Hw Hnl Hps Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  cases key
  · iExactEq Hb; rfl
  isplitl [Hkey]; · iExactEq Hkey; rfl
  iExactEq Hb; rfl

/-- (I-S, I-B; ledger "the running backend's pin in the view", data-r5 lead 8) **The store side of `SrvLent.rmOpt` at
`restartDMB`**: from code's ticket `bornRunCode … γB i` and the cap's receipt at `a` read off the ticket's own backend
at its names `γB` (`runHBAt … r γB`'s sync output: the server's `srvKVSyncedAt_cap` at its backend `d.γB = γB`;
ledger "The install ticket indexed by the backend's names"), an NC
update of the store's invariant gives the ticket back (its ceiling raised), the floor's lower bound at `a` and the
removal facts below `a` given the WAL's commit bound at `a` (codex-1's `Cb`). -/
theorem bornRunCode_rmSup (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    [∀ j, Timeless (WLb j)] (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (γB : BNames) (i : Ino) (a : Nat) (idx : w64) (ha : a ≤ uint.nat idx) (owner : Option GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    bornRunCode c img eqD L γd γf WLb γB i idx owner ∗
      (∀ (γs : GName) (r : GName × Ino × Option Nat × GName), runWriterB c L γf γs r γB owner -∗
        |={⊤}=> runCapB owner r.2.2.2 a) ∗
      □ (⌜0 < a⌝ → floorNz γf)
      ⊢ |NC={⊤}=> (bornRunCode c img eqD L γd γf WLb γB i idx owner ∗ monoNatLbOwn γf a ∗
        □ (□ WLb a -∗ ∀ j : w64, ⌜uint.nat j < a⌝ -∗ rmTB γf WLb j)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrun, Hcap, #Hnz⟩ Hnc
  iunfold bornRunCode at Hrun
  icases Hrun with ⟨%g, %u, %r, %hx, #Hs, Hv, #Hrh⟩
  imod Hcap $$ %g.γb %r Hrh with #Hlb
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -⟩
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  imod bornRunRep_rmRaise c eqD L g γd γf WLb hW u a r owner $$ [Hi Hv Hlb] with ⟨Hrep, Hv, #Hf, #Hrm⟩
  · iframe Hi Hv Hlb Hnz
  imod Hclose $$ [Hrep] with -
  · inext; iexact Hrep
  imodintro
  iframe Hnc Hf Hrm
  iunfold bornRunCode
  iexists g, max u a, r
  iframe Hs Hv Hrh
  ipureintro; exact ⟨hx.1, hx.2.1, by have := hx.2.2; omega⟩

end rmSup

end Skel
end etcd_dist
end EtcdGrove
end Perennial
