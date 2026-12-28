/- Lean-first (no Rocq counterpart).

# A blank history across a crash (B4 S15, 2026-12-04, `notes/etcd-crash-b4.md` F0)

`walHistH h [] true` (`WalRecsH.lean`, sealed): the WAL `h` opened at `Create`'s history, nothing saved (a first
start's keep slot between `wal.Create` and `newRaftNode`, `walNoSaveF`'s right arm). Across a crash
(`walCrashWal`), the new generation's WAL directory holds no WAL (only if it was unnamed), or the WAL at
incarnation `0` with the empty history, nothing purged, the same metadata and sized
(`walDiskAt_crash_blank_keep`: every crash image of `[]` is `[]`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DiscardCrash
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section blank
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The history of the WAL `Create` leaves is empty** (`walHistH`'s introduction at `walDurFresh`): the fresh WAL's
disk at the handle's incarnation, its name durable, and the history's authority at the empty history. What a client's
end update of `wal.Create.specSrv` is committed with. -/
theorem walHistH_fresh (h : WalH GF) :
    letI := h.W
    WalFs.walDiskAtI h.dir h.γ.inc (walDurFresh h.md) ∗ WalFs.walNamed h.dir h.γ.inc ∗
      monoListAuthOwn h.γh 1 (walDurFresh h.md).H ⊢ walHistH h [] true := by
  letI := h.W
  unfold walHistH
  iintro ⟨Hd, #Hn, Ha⟩
  iexists walDurFresh h.md
  iframe Hd Ha Hn
  ipureintro
  refine ⟨rfl, rfl, fun _ => ?_, rfl, rfl, rfl⟩
  unfold walEntsSized walDurFresh
  simp

/-- **A blank history across a crash**: from the crash view and `walHistH h [] true` (given back), the new
generation `W'`'s WAL directory `h.dir` at incarnation `0`: a WAL with the empty history, nothing purged
(`cut = 0`), `h`'s metadata, sized, its entry durable (B4 S19: `walNamed_crash_keep`, from `walHistH`'s `walNamed`).
(B4 S20, 2026-12-04) No "no WAL" case: the WAL is named, so the crash keeps it (`walDiskAt_crash_named_keep`). -/
theorem walHistH_crash_blank (h : WalH GF) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h [] true ⊢
      walHistH h [] true ∗
        ∃ d' : WalDur, WalFs.walDiskAtI (W := W') h.dir 0 d' ∗
          ⌜d'.H = [] ∧ d'.cut = 0 ∧ d'.metadata = h.md ∧ d'.sized = true ∧ d'.pur = 0⌝ ∗
          WalFs.walNamed (W := W') h.dir 0 := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩⟩
  obtain ⟨hm, hsz, hes, hH⟩ := hf
  have hd0 : d.H = [] := by
    simpa [walSrvHist] using hH.1
  icases WalFs.walDiskAt_crash_named_keep h.W W' h.dir h.γ.inc d $$ Hcs Hd Hn with
    ⟨Hd, %I, %k, ⟨%hI, %hk⟩, Hd', #Hn'⟩
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hm, hsz, hes, hH⟩
  have hI0 : I = [] := by
    have hl := walImg_length_le hI
    rw [hd0] at hl
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
  iexists _
  iframe Hd' Hn'
  ipureintro
  refine ⟨hI0, ?_, hm, hsz, ?_⟩ <;> subst hI0
  · simpa using hk
  · simp

/-- **`walHistH_crash_blank` for a clean incarnation** (`hNT`, WT-1's route (1), 2026-12-05): the new generation's
incarnation `0` of `h.dir` recorded clean too (`walDiskAt_crash_clean_named_keep`). -/
theorem walHistH_crash_blank_clean (h : WalH GF) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h [] true ∗ WalFs.walCleanI (W := h.W) h.dir h.γ.inc ⊢
      walHistH h [] true ∗
        ∃ d' : WalDur, WalFs.walDiskAtI (W := W') h.dir 0 d' ∗
          ⌜d'.H = [] ∧ d'.cut = 0 ∧ d'.metadata = h.md ∧ d'.sized = true ∧ d'.pur = 0⌝ ∗
          WalFs.walNamed (W := W') h.dir 0 ∗ WalFs.walCleanI (W := W') h.dir 0 := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩, #Hcl⟩
  obtain ⟨hm, hsz, hes, hH⟩ := hf
  have hd0 : d.H = [] := by
    simpa [walSrvHist] using hH.1
  icases WalFs.walNamed_crash_keep h.W W' h.dir h.γ.inc d $$ Hcs Hd Hn with ⟨Hcs, Hd, #Hn'⟩
  icases WalFs.walDiskAt_crash_clean_named_keep h.W W' h.dir h.γ.inc d hd0 $$ Hcs Hd Hn Hcl with
    ⟨Hd, %I, %k, ⟨%hI, %hk⟩, Hd', #Hcl'⟩
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hm, hsz, hes, hH⟩
  have hI0 : I = [] := by
    have hl := walImg_length_le hI
    rw [hd0] at hl
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
  iexists _
  iframe Hd' Hn' Hcl'
  ipureintro
  refine ⟨hI0, ?_, hm, hsz, ?_⟩ <;> subst hI0
  · simpa using hk
  · simp

omit hG sem in
/-- (B4 S20) **`walHistH` does not depend on the generation's local state** (its body names only the WAL's ghost
state). -/
theorem walHistH_genEq {G : GooseGlobalGS HasLC.hasLC GF} (L L' : GooseLocalGS GF) (h : WalH GF) (Hs : WalHist)
    (sized : Bool) : walHistH (hG := ⟨G, L⟩) h Hs sized = walHistH (hG := ⟨G, L'⟩) h Hs sized := by
  unfold walHistH; rfl

/-- (B4 S17, 2026-12-04) **An opened WAL's entry is durable** (`walHistH`'s `walNamed`, persistent). -/
theorem walHistH_named (h : WalH GF) (Hs : WalHist) (sized : Bool) :
    letI := h.ext; letI := h.semOk; letI := h.has
    walHistH h Hs sized ⊢ walHistH h Hs sized ∗ WalFs.walNamed (W := h.W) h.dir h.γ.inc := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨%d, Hd, Ha, #Hn, %hf⟩
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact hf
  iexact Hn

end blank

end EtcdGrove
end Perennial

end
