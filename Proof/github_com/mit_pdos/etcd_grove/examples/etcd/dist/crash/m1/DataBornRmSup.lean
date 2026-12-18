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

/-- (I-S, I-B; see the module docstring) **The floor raise at the running view**: from the representation, code's
half of the view at `BornPh.run u r` and the cap's receipt at `a` for the running backend's pin `r` (the view names it,
ledger "the running backend's pin in the view": the arm's cap is `r.2.2.2`), the representation back with the view at
`BornPh.run (max u a) r`, the floor's lower bound at `a` (the right disjunct of `srvSnapSd γsd γf a`, the restart mode's
`Own`), and the removal facts below `a` given the WAL's commit bound at `a`. -/
theorem bornRunRep_rmRaise (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (u a : Nat)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) ∗ runCapB owner r.2.2.2 a ∗
      □ (⌜0 < a⌝ → floorNz γf) ⊢ |==>
      (dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none (max u a) r false owner) ∗
        monoNatLbOwn γf a ∗ □ (□ WLb a -∗ ∀ j : w64, ⌜uint.nat j < a⌝ -∗ rmTB γf WLb j)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #Hlb, #Hnz⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [BornPh.inst] at Htr
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  have hr : r.2.2.2 = γc := by rw [hf.2.2.2.2.1]
  rw [hr]
  icases runCapB_read L g r.2.1 γt i0 d.prov γc owner a $$ [Hpk $Hlb] with ⟨Hpk, #Hcap⟩
  · iexact Hpk
  ihave Hfr := floorCeilB_mono γf γc u (max u a) (Nat.le_max_left u a) $$ Hfr
  imod floorCeilB_raise γf γc (max u a) a (Nat.le_max_right u a) $$ Hfr Hcap Hnz with ⟨Hfr, #Hf⟩
  ihave #Hrm := rmTB_below γf WLb hW a $$ Hf
  imod ghostVar_update_halves (BornPh.running none none (max u a) r false owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv Hf Hrm
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running none none (max u a) r false owner)
  iframe Hv'
  isimp only [BornPh.inst]
  iframe Htr
  isimp only [dataBodyB]
  iframe Hsn Hfl
  isplitr
  · ipureintro; exact ⟨hpr.1, hpr.2.1, (fun j h => by cases h), hpr.2.2.2⟩
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  ipureintro; exact hf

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
