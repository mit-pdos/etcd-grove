/- Lean-first (no Rocq counterpart).

# `wal.Discard`'s two updates and `wal.Create`'s rename served from the WAL row's lend (hNS H7, steps 8, 12; 2026-12-09)

Bootstrap's first-start branch lends the WAL row once while the slot's `e` is false
(`notes/n3/h7-composition-plan.md` §2.2, "one lend"), and serves `wal.Discard.spec`'s two updates from the lend
invariant alone, without opening the keep slot:
* `AU₁` (plain): the content from `(ic, some d)` to `(ic+1, some {d with named := false})`, the clean fact at
  `ic+1` from the update's post's wand applied to the content's clean fact at `ic` (F2′, coordinator-E #84
  7544113385; ledger 2026-12-09 #92 H7-walarm);
* `AU₂` (crash-aware): the content to `(ic+2, none)`.

Code's half of the lend's state ghost `γs` follows the content, so that the cancel at the next slot opening finds
the state (`walLentC_agree`).

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalRowLend
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

/-- The lend's invariant is in the WAL's client update mask (`WalFs.walAuMask`). -/
theorem walLentN_sub_walAuMask : (↑walLentN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑walLentN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑walLentN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑walLentN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

section disc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, step 8) **`wal.Discard`'s first update from the lend**: with code's half of the token and of the
state ghost at `(ic, some d0)`, the plain update renaming the WAL away; its commit leaves the lend at
`(ic+1, some {d0 with named := false})`, clean by the update's post's wand on the content's clean fact (F2′), and gives code's halves back at that
state. -/
theorem walLent_discAU₁ (h : WalH GF) (γl γs : GName) (ic : Nat) (d0 : WalDur) :
    (letI := h.ext; letI := h.semOk; letI := h.has
    inv walLentN (walLentI h γl γs) ⊢ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      ghostVar γs (1 : Qp).half (ic, some d0) -∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir ic d }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir (ic + 1) { d with named := false } ∗
            □ (WalFs.walCleanI (W := h.W) h.dir ic -∗ WalFs.walCleanI (W := h.W) h.dir (ic + 1)),
          COMM dghostVar γl (DFrac.own (1 : Qp).half) () ∗
            ghostVar γs (1 : Qp).half (ic + 1, some { d with named := false }) }>) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Ht Hs2
  iauintro
  unfold atomic_acc
  imod walLent_acc h γl γs WalFs.walAuMask walLentN_sub_walAuMask $$ Hinv Ht with ⟨Hc, Ht, Hcl⟩
  ihave ⟨Hc, Hs1, Hs2⟩ := walLentC_agree h γs ic (some d0) $$ Hc Hs2
  iunfold walLentCI at Hc
  icases Hc with ⟨Hd, %hd, #Hcln⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d0
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  isplit
  · iintro Hd
    imod Hclose with -
    imod Hcl $$ [Hd Hs1] with -
    · iapply (walLentC_iff h γs).2
      iexists ic, some d0
      iframe Hs1
      iunfold walLentCI
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd Hcln
      ipureintro; exact hd
    imodintro
    iframe Ht Hs2
  · iintro ⟨Hd, #Hw⟩
    icases Hcln with (%e | #Hc0)
    · cases e
    ihave #Hcln1 := Hw $$ Hc0
    imod Hclose with -
    imod ghostVar_update_halves (GF := GF) (ic + 1, some { d0 with named := false }) γs _ _ $$ Hs1 Hs2
      with ⟨Hs1, Hs2⟩
    imod Hcl $$ [Hd Hs1] with -
    · iapply (walLentC_iff h γs).2
      iexists ic + 1, some { d0 with named := false }
      iframe Hs1
      iunfold walLentCI
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      isplitr
      · ipureintro
        intro d e
        cases e
        exact hd d0 rfl
      iright; iexact Hcln1
    imodintro
    iframe Ht Hs2

/-- (hNS H7, step 8) **`wal.Discard`'s second update from the lend**: with code's half of the token and of the
state ghost at `(ic+1, some d1)`, the crash-aware update removing the WAL; its commit leaves the lend at
`(ic+2, none)` and gives code's halves back at that state. -/
theorem walLent_discAU₂ (h : WalH GF) (γl γs : GName) (ic : Nat) (d1 : WalDur) :
    (letI := h.ext; letI := h.semOk; letI := h.has
    inv walLentN (walLentI h γl γs) ⊢ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      ghostVar γs (1 : Qp).half (ic + 1, some d1) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir (ic + 1) d }> @ WalFs.walAuMask, ∅
        <{ WalFs.walAbsentI (W := h.W) h.dir (ic + 2),
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            (dghostVar γl (DFrac.own (1 : Qp).half) () ∗ ghostVar γs (1 : Qp).half (ic + 2, (none : Option WalDur))) }>) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Ht Hs2 Hnc
  iauintro
  unfold atomic_acc
  imod walLent_acc h γl γs WalFs.walAuMask walLentN_sub_walAuMask $$ Hinv Ht with ⟨Hc, Ht, Hcl⟩
  ihave ⟨Hc, Hs1, Hs2⟩ := walLentC_agree h γs (ic + 1) (some d1) $$ Hc Hs2
  iunfold walLentCI at Hc
  icases Hc with ⟨Hd, %hd, #Hcln⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d1
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  isplit
  · iintro Hd
    imod Hclose with -
    imod Hcl $$ [Hd Hs1] with -
    · iapply (walLentC_iff h γs).2
      iexists ic + 1, some d1
      iframe Hs1
      iunfold walLentCI
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd Hcln
      ipureintro; exact hd
    imodintro
    iframe Ht Hs2 Hnc
  · iintro Hd
    imod Hclose with -
    imod ghostVar_update_halves (GF := GF) (ic + 2, (none : Option WalDur)) γs _ _ $$ Hs1 Hs2
      with ⟨Hs1, Hs2⟩
    imod Hcl $$ [Hd Hs1] with -
    · iapply (walLentC_iff h γs).2
      iexists ic + 2, none
      iframe Hs1
      iunfold walLentCI
      iunfold WalFs.walAbsentI at Hd
      iframe Hd
      isplitr
      · ipureintro
        intro d e
        cases e
      ileft; ipureintro; rfl
    imodintro
    iframe Hnc Ht Hs2

/-- (hNS H7, step 12) **`wal.Create`'s rename from the lend** (`wal.Create.specSrv`'s plain update): with code's half
of the token and of the state ghost at `(i, o)`, `o` one `Exist`'s `false` allows, the update giving the fresh WAL at
the same incarnation, clean; its commit leaves the lend at `(i, some (walDurFresh md))` (a server's metadata:
`walNoSaveD`) and gives code's halves back at that state, for the end update's cancel (`walNoSaveR_createEnd`). -/
theorem walLent_createAU (h : WalH GF) (γl γs : GName) (i : Nat) (o : Option WalDur) (md : List w8)
    (ho : wal.ExistFalseOk o) (hmd : ∃ id cid : w64, md = walMetaEnc id cid) :
    (letI := h.ext; letI := h.semOk; letI := h.has
    inv walLentN (walLentI h γl γs) ⊢ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      ghostVar γs (1 : Qp).half (i, o) -∗
      AU <{ ∃∃ (i' : Nat) (o' : Option WalDur), WalFs.walDirIsI (W := h.W) h.dir i' o' ∗ ⌜wal.ExistFalseOk o'⌝ }>
        @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir i' (walDurFresh md) ∗ WalFs.walCleanI (W := h.W) h.dir i' ∗
            WalFs.walPreZ (W := h.W) h.dir,
          COMM dghostVar γl (DFrac.own (1 : Qp).half) () ∗
            ghostVar γs (1 : Qp).half (i', some (walDurFresh md)) }>) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Ht Hs2
  iauintro
  unfold atomic_acc
  imod walLent_acc h γl γs WalFs.walAuMask walLentN_sub_walAuMask $$ Hinv Ht with ⟨Hc, Ht, Hcl⟩
  ihave ⟨Hc, Hs1, Hs2⟩ := walLentC_agree h γs i o $$ Hc Hs2
  iunfold walLentCI at Hc
  icases Hc with ⟨Hd, %hd, Hcln⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists i, o
  isplitl [Hd]
  · iframe Hd; ipureintro; exact ho
  isplit
  · iintro ⟨Hd, -⟩
    imod Hclose with -
    imod Hcl $$ [Hd Hs1 Hcln] with -
    · iapply (walLentC_iff h γs).2
      iexists i, o
      iframe Hs1
      iunfold walLentCI
      iframe Hd Hcln
      ipureintro; exact hd
    imodintro
    iframe Ht Hs2
  · iintro ⟨Hd, #Hcln1, -⟩
    imod Hclose with -
    imod ghostVar_update_halves (GF := GF) (i, some (walDurFresh md)) γs _ _ $$ Hs1 Hs2 with ⟨Hs1, Hs2⟩
    imod Hcl $$ [Hd Hs1] with -
    · iapply (walLentC_iff h γs).2
      iexists i, some (walDurFresh md)
      iframe Hs1
      iunfold walLentCI
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      isplitr
      · ipureintro
        intro d e
        cases e
        exact ⟨rfl, rfl, hmd, rfl, rfl⟩
      iright; iexact Hcln1
    imodintro
    iframe Ht Hs2

end disc

end EtcdGrove
end Perennial
