/- Lean-first (no Rocq counterpart).

**SCRATCH (WIP, not for landing; coordinator rule 2026-12-11).** The hard ghost steps of the γco correction to P15 (b)
(C) (#92 7617365909, 7617378841), checked against draft definitions before E rules: the generation's current-open
name `γco` (a draft `DataG` field, here a parameter), code's half `dataCurOwnS`, and `dataCurOS`. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

noncomputable section scratch
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- Draft: code's half of the generation's current open (`γco` a draft `DataG` field). -/
def dataCurOwnS (γco : GName) (o : DataO) : IProp GF := ghostVar γco (1 : Qp).half o

/-- Draft: code's tie to the current open at the phase. -/
def dataCurOS (γco : GName) (ph : DataPh) (o : DataO) : IProp GF :=
  iprop((⌜ph = .run true⌝ ∗ dataCurOwnS γco o) ∨ ⌜∃ j, ph = .live j true o⌝)

/-- (0) **Per generation**: allocated whole at the generation's boot, beside `γrt` (the body's pre-run arms hold it). -/
theorem scr_alloc (o : DataO) : ⊢ |==> ∃ γco : GName, ghostVar (GF := GF) γco 1 o :=
  ghostVar_alloc o

/-- (a) **`dataLive_dur`'s take**: code's half at `o`, the body's half at its open `n` (the `live j false m` arm) and the
body's `dataLive n`: `o = n`, `n` retired by the body alone, γco moved to `m`, whole in the body (`live j true m`). -/
theorem scr_dur (γco : GName) (o n m : DataO) :
    dataCurOwnS (GF := GF) γco o ∗ ghostVar γco (1 : Qp).half n ∗ dataLive n ⊢
      |==> (⌜o = n⌝ ∗ dataRetired n ∗ ghostVar γco 1 m) := by
  unfold dataCurOwnS
  iintro ⟨Hc, Hb, Hl⟩
  icases ghostVar_agree γco o _ n _ $$ Hc Hb with %he
  subst he
  ihave Hr := dataLive_retire o $$ Hl
  imod Hr
  icases Hr with #Hr
  imod ghostVar_update_halves m γco o o $$ Hc Hb with ⟨Hc, Hb⟩
  ihave Hw := (ghostVar_split_half γco (1 : Qp) m).2 $$ [Hc Hb]
  · iframe Hc Hb
  imodintro
  iframe Hr Hw
  ipureintro; rfl

/-- (b), (e) **The give-back** (`ropen m → run true`: `dataPostRun`, the server's `dataPostRunL`; the birth's `moved →
run true`): the body's whole γco at its open split, code gets `dataCurOwnS γco m`. -/
theorem scr_split (γco : GName) (m : DataO) :
    ghostVar (GF := GF) γco 1 m ⊢ ghostVar γco (1 : Qp).half m ∗ dataCurOwnS γco m := by
  unfold dataCurOwnS
  iintro H
  iapply (ghostVar_split_half γco (1 : Qp) m).1 $$ H

/-- (c) **The law's refutation at `run true`**: code's half at `o` agrees with the body's at `n`; the body's `dataLive n`
refutes `▷ dataRetired o`, so the sync output is the client's, and KBout at the payload's pair gives the bound. -/
theorem scr_law (γco : GName) (cl : DataCl GF) (o n : DataO) (Dl Dc D : backend.Data)
    (hKB : cl.KBc Dl Dc ∗ cl.Out D ⊢ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝) :
    dataCurOwnS (GF := GF) γco o ∗ ghostVar γco (1 : Qp).half n ∗ dataLive n ∗ ▷ □ dataOutw o cl.Out D ∗
      cl.KBc Dl Dc ⊢
      |={⊤}=> (dataCurOwnS γco o ∗ ghostVar γco (1 : Qp).half n ∗ dataLive n ∗ cl.KBc Dl Dc ∗
        ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝) := by
  haveI := cl.hKBt Dl Dc
  unfold dataCurOwnS dataOutw
  iintro ⟨Hc, Hb, Hl, Ho, HK⟩
  icases ghostVar_agree γco o _ n _ $$ Hc Hb with %he
  subst he
  icases Ho with #(Hr | Ho)
  · imod Hr with #Hr
    iexfalso; iapply dataLive_retired o $$ [$Hl $Hr]
  have hKB' : ⊢ cl.KBc Dl Dc -∗ cl.Out D -∗ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝ := by
    iintro H1 H2; iapply hKB; iframe H1 H2
  ihave Hp : iprop(▷ (cl.KBc Dl Dc ∗ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝)) $$ [HK]
  · inext
    icases hKB' $$ HK Ho with %h
    iframe HK
    ipureintro; exact h
  imod Hp with ⟨HK, %h⟩
  imodintro
  iframe Hc Hb Hl HK
  ipureintro; exact h

/-- (d) **A crash**: γco is per generation, so the crash drops both halves (the body's crash arms do not read it; the
next boot allocates a fresh γco, `scr_alloc`, and code's half is gone with the generation's resources). -/
theorem scr_crash (γco : GName) (n : DataO) : ghostVar (GF := GF) γco (1 : Qp).half n ⊢ emp := by
  iintro -; iempintro

end scratch

end Robust
end EtcdGrove
end Perennial
