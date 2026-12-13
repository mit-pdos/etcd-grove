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

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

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

/-- (I-S, I-B; see the module docstring) **The floor raise at the running view**: from the representation, code's
half of the view at `BornPh.run u` and the cap's receipt at `a` for the arm's running backend's pin, the
representation back with the view at `BornPh.run (max u a)`, and the removal facts below `a` given the WAL's commit
bound at `a`. The receipt is taken at the arm's pin (`dataPinK g.γK x`, cap `x.2.2.2`): the caller ties it to the
backend whose sync it read. -/
theorem bornRunRep_rmRaise (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (u a : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.run u) ∗
      (∀ x : GName × Ino × Option Nat × GName, Robust.dataPinK g.γK x -∗ monoNatLbOwn x.2.2.2 a) ⊢ |==>
      (dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (max u a)) ∗
        □ (□ WLb a -∗ ∀ j : w64, ⌜uint.nat j < a⌝ -∗ rmTB γf WLb j)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, Hcap⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [BornPh.run, BornPh.inst] at Htr
  isimp only [BornPh.run, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %hf, #HpR, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  ihave #Hlb := Hcap $$ %(γt, i0, d.prov, γc) Hpk
  ihave Hfr := floorCeilB_mono γf γc u (max u a) (Nat.le_max_left u a) $$ Hfr
  imod floorCeilB_raise γf γc (max u a) a (Nat.le_max_right u a) $$ Hfr Hlb with ⟨Hfr, #Hf⟩
  ihave #Hrm := rmTB_below γf WLb hW a $$ Hf
  imod ghostVar_update_halves (BornPh.run (max u a)) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv Hrm
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.run (max u a))
  iframe Hv'
  isimp only [BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [dataBodyB]
  iframe Hsn Hfl
  isplitr
  · ipureintro; exact ⟨hpr.1, hpr.2.1, fun j h => by cases h⟩
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc
  iframe HpR H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  ipureintro; exact hf

end rmSup

end Skel
end etcd_dist
end EtcdGrove
end Perennial
