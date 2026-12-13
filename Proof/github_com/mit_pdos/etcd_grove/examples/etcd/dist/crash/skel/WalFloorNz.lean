/- Lean-first (no Rocq counterpart).

**The positive-WAL witness of a generation's floor** (I-W, I-S; WAL lead 77, codex-1 #92 7680658731, 7681013406,
7681022972; lead 71's `floorNz`, moved below `ImgR`'s realization): `floorNz γf`, the member's `ImgR.HN`. Either the
generation's boot WAL (`walBootPin`) already has a synced record (a restart: `walSyncedPos_restart`), or the keep's
handed log through the live slot (`walPinNz`, a first start). The keep's crash reads either arm as a synced record:
the restart keep from its boot bound (`hBoot.2 hb`, `real/WalCrashW33{,R}`), the first start's keep by refuting the
boot arm at its unsynced boot pin and reading the handed log (`floorNz_fresh`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove.Robust

attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

section floorNz
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- (I-W, I-S; WAL lead 77, codex-1 #92 7681022972: one `HN := floorNz γf` with both alternatives) **The positive-WAL
witness of the generation `γf`**: the boot WAL already has a synced record, or the live slot's handed log is
non-empty (`walPinNz`). The floor rows hold `□ (⌜0 < f⌝ → floorNz γf)`; the member's crash reads it through the keep's
wand `□ (floorNz γf -∗ ⌜walSyncedPos …⌝)`. Persistent. -/
def floorNz (γf : GName) : IProp GF :=
  iprop((∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜Skel.Model.walSyncedPos (walOf w0)⌝) ∨ walPinNz γf)

instance floorNz_persistent (γf : GName) : Persistent (floorNz (GF := GF) γf) := by
  unfold floorNz; infer_instance

instance floorNz_timeless (γf : GName) : Timeless (floorNz (GF := GF) γf) := by
  unfold floorNz; infer_instance

/-- **The boot arm** (I-W): a boot pin at a synced WAL is the witness. -/
theorem floorNz_boot (γf : GName) (w0 : WalAbs) (h : Skel.Model.walSyncedPos (walOf w0)) :
    walBootPin (GF := GF) γf w0 ⊢ floorNz γf := by
  iintro #Hb
  iunfold floorNz
  ileft
  iexists w0
  iframe Hb
  ipureintro; exact h

/-- **The handed arm** (I-W). -/
theorem floorNz_handed (γf : GName) : walPinNz (GF := GF) γf ⊢ floorNz γf := by
  iintro #H
  iunfold floorNz
  iright
  iexact H

end floorNz

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **A restart's boot WAL is synced** (I-W): the open's at-rest WAL is the history `Hs` at its full mark, and it has a
record (`walNz Hs ≠ []`, `original_read`), so its synced mark is positive. -/
theorem walSyncedPos_restart {md : WalMeta} {Hs : WalHist} (hnz : walNz Hs ≠ []) :
    Skel.Model.walSyncedPos (walOf (walAbsOfHist md Hs Hs.length)) := by
  refine ⟨md, _, _, rfl, ?_⟩
  rw [List.take_length]
  exact List.length_pos_iff.2 hnz

/-- **The restart open's boot arm** (I-W; WAL lead 77, codex-1 7681013406 "test the positive boot arm"): a restart's
boot pin is at its at-rest WAL `walAbsOfHist md Hs |Hs|` with a record, so `floorNz γf` holds by the boot arm. -/
theorem floorNz_restart (γf : GName) {md : WalMeta} {Hs : WalHist}
    (hnz : walNz Hs ≠ []) : walBootPin (GF := GF) γf (walAbsOfHist md Hs Hs.length) ⊢ floorNz γf :=
  floorNz_boot γf _ (walSyncedPos_restart hnz)

/-- **The first start's conversion** (I-W; WAL lead 77): at a boot pin of an unsynced WAL (`PreDB`'s) the boot arm is
refuted (`walBootPin_agree`), and at the live shot naming the keep's list `ν.cm` the handed arm is the keep's
`walHandedNz ν` (`walPinNz_handed`). -/
theorem floorNz_fresh (γf γw γc : GName) (ν : WalNames GF) {w0 : WalAbs}
    (hns : ¬ Skel.Model.walSyncedPos (walOf w0)) :
    ⊢ walBootPin (GF := GF) γf w0 -∗ walPinK γf γw ν.cm γc -∗ □ (floorNz γf -∗ walHandedNz ν) := by
  iintro #Hb #Hk
  ihave #Hh := walPinNz_handed γf γw γc ν $$ Hk
  iintro !> Hn
  iunfold floorNz at Hn
  icases Hn with (⟨%w1, #Hb1, %hs⟩ | Hn)
  · ihave %he := walBootPin_agree γf w1 w0 $$ Hb1 Hb
    subst he
    exact (hns hs).elim
  · iapply Hh $$ Hn

end fresh

end Skel
end etcd_dist
end EtcdGrove
end Perennial
