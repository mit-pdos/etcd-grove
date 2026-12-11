/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): a born member's crash leaves a disk at rest that restarts at an image**
(design §1-§3: I-R, I-W, I-B, I-S, I-CU). This is the facade's law (3) `crash` at `.image`, at the level of the
components:
- the member invariant `memberInvB` is opened with the generation's `crashed`. Its body is taken and its crashed arm
  left, with the token `γt` its opener holds; a second token would be contradictory.
- the data store's crash law (`dataStoreB_crash.spec`, K3; under S2 it reads the open backend's payload, whose I-L
  certificate gives `DataOk` of the current data, finding S2 of the restart helper) gives the next state `d'`.
- the WAL's live representation's crash law (`walLive_crash.spec`, K3: `rnDurK_crash.law` with `walAbsCrash`) gives
  the next WAL state `w'` (born, at rest), raft's durable state `S`, and the receipt that `w'`'s newest valid
  snapshot is available.
- K1's `recover_image` then gives the image (`image_of_crash`, pure).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.RsComp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs Perennial.EtcdGrove.Robust
open go_etcd_io.raft.v3

section pure
variable [GooseExts] (K : RsK1)

/-- **The pure crash composition** (I-B + I-S + I-CU). From the member's coupling before the crash, the data
store's crash outcome and the WAL's (born and at rest, its newest valid snapshot receipted), `recover` is an image
whose backend is `Img`. Uses K1's `recover_image.law`. -/
theorem image_of_crash (hrec : (RsK1.recover_image.law K))
    (d d' : K.Dat) (A : GMap Nat Unit) (w' : WalAbs) (S : RaftState)
    (hok : K.MOk d A) (hd' : K.DataOk d' ∧ ∀ j, K.SnapAvail d j → K.SnapAvail d' j)
    (hw' : w'.born) (hj : A.lookup (K.walSnapIdx w') = some ()) :
    ∃ σ D, K.recover w' d' S = .image ⟨σ, D, S⟩ ∧ K.Img D :=
  hrec w' d' S hw' hd'.1 (hd'.2 _ (hok.2 _ hj))

end pure

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable (K : RsK1) [hK : Pos.Countable K.Dat]

/-- **The data store's crash law** (K3; I-B, I-L, I-S). The store's invariant with the member's half at `d`, the
coupling `MOk d A` and the generation's `crashed` give a next state `d'` at rest (`RestD`, the next generation's
closed data directory) with `DataOk d'` that keeps every available snapshot available. Under S2, `d'` is a crash of
the open backend's *current* data, held in the payload, not of the frozen `d`. The payload's I-L certificate makes it
`Img`. Sources: `dataBody_crash` (`R/DataCrash.lean`) with the KB payload replaced by I-L. -/
abbrev dataStoreB_crash.spec (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tokD : IProp GF)
    (RestD : K.Dat → IProp GF) : Prop :=
  ∀ (d : K.Dat) (A : GMap Nat Unit), K.MOk d A →
    ⊢ dataStoreInv (L := L) K Nd γd RepD tokD -∗ dataAbs K γd (1 : Qp).half d -∗ tokD -∗ crashed (GF := GF) ={⊤}=∗
      ∃ d', ⌜K.DataOk d' ∧ ∀ j, K.SnapAvail d j → K.SnapAvail d' j⌝ ∗ RestD d'

/-- **The WAL's live representation's crash law** (K3; I-R, I-W, I-S). The invariant and the generation's `crashed`
give the next WAL state `w'`, born and at rest (`walAbsCrash`'s successor of a born `w`: `walAbsCrash_born`,
`walAbsCrash_rest`), raft's durable state `S` with the protocol side `Proto S` (`raftState … S ∗ nodeVacant`,
`StorageHoldsHF S σ`: `rnDurK_crash.law`), the next generation's closed WAL `RestW w'`, and the receipt of `w'`'s
newest valid snapshot. -/
abbrev walLive_crash.spec (Nw : Namespace) (γw γa : GName) (RepL : WalAbs → IProp GF) (tokW : IProp GF)
    (RestW : WalAbs → IProp GF) (Proto : RaftState → IProp GF) : Prop :=
  ⊢ walLiveInv (L := L) Nw γw RepL tokW -∗ tokW -∗ crashed (GF := GF) ={⊤}=∗
      ∃ (w' : WalAbs) (S : RaftState), ⌜w'.born ∧ w'.rest⌝ ∗ snapAvailR γa (K.walSnapIdx w') ∗ RestW w' ∗ Proto S

/-- **A born member's crash restarts at an image** (the facade's law (3) at `.image`, component level). -/
theorem member_crash_image (hrec : (RsK1.recover_image.law K))
    (Nd Nw : Namespace)
    (γw γd γa γt : GName) (RepL : WalAbs → IProp GF) (RepD : K.Dat → IProp GF) (tokW tokD : IProp GF)
    (RestW : WalAbs → IProp GF) (RestD : K.Dat → IProp GF) (Proto : RaftState → IProp GF)
    (hD : dataStoreB_crash.spec (L := L) K Nd γd RepD tokD RestD)
    (hW : walLive_crash.spec (L := L) K Nw γw γa RepL tokW RestW Proto) :
    ⊢ memberInvB (L := L) K γd γa γt -∗ walLiveInv (L := L) Nw γw RepL tokW -∗
      dataStoreInv (L := L) K Nd γd RepD tokD -∗ token (GF := GF) γt -∗ tokW -∗ tokD -∗ crashed (GF := GF) ={⊤}=∗
      ∃ (w' : WalAbs) (d' : K.Dat) (S : RaftState) (σ : StorContents) (D : backend.Data),
        ⌜K.recover w' d' S = .image ⟨σ, D, S⟩ ∧ K.Img D ∧ w'.rest⌝ ∗ RestW w' ∗ RestD d' ∗ Proto S := by
  iintro #Hm #Hw #Hd Ht HtW HtD #Hcr
  iunfold memberInvB at Hm
  imod inv_acc (show (↑memberBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hm with ⟨Hi, Hclose⟩
  imod Hi with (HB | ⟨-, Ht2⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Ht Ht2
  imod Hclose $$ [Ht] with -
  · inext; iright; iframe Hcr Ht
  iunfold memberBodyB at HB
  icases HB with ⟨%d, %A, Hdh, HA, %hok⟩
  imod hD d A hok $$ Hd Hdh HtD Hcr with ⟨%d', %hd', HRd⟩
  imod hW $$ Hw HtW Hcr with ⟨%w', %S, %hbr, #Hj, HRw, HP⟩
  obtain ⟨hb, hr⟩ := hbr
  iunfold snapAvailR at Hj
  ihave %hj := ghost_map_lookup $$ HA Hj
  obtain ⟨σ, D, hσ, hD'⟩ := image_of_crash K hrec d d' A w' S hok hd' hb hj
  imodintro
  iexists w', d', S, σ, D
  iframe HRw HRd HP
  ipureintro
  exact ⟨hσ, hD', hr⟩

end crash

end Skel
end EtcdGrove
end Perennial
