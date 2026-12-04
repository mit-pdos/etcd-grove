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

/-- **A blank history across a crash**: from the crash view and `walHistH h [] true` (given back), the new
generation `W'`'s WAL directory `h.dir` at incarnation `0`: no WAL, or a WAL with the empty history, nothing
purged (`cut = 0`), `h`'s metadata, sized, its entry durable (B4 S19: `walNamed_crash_keep`, from `walHistH`'s
`walNamed`). -/
theorem walHistH_crash_blank (h : WalH GF) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h [] true ⊢
      walHistH h [] true ∗ (WalFs.walAbsentI (W := W') h.dir 0 ∨
        ∃ d' : WalDur, WalFs.walDiskAtI (W := W') h.dir 0 d' ∗
          ⌜d'.H = [] ∧ d'.cut = 0 ∧ d'.metadata = h.md ∧ d'.sized = true⌝ ∗
          WalFs.walNamed (W := W') h.dir 0) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩⟩
  obtain ⟨hm, hsz, hes, hH⟩ := hf
  have hd0 : d.H = [] := by
    simpa [walSrvHist] using hH
  have hb : WalFs.walBlank (d.H.map WalOpG.toM) := by
    rw [hd0]; intro o ho; cases ho
  icases WalFs.walNamed_crash_keep h.W W' h.dir h.γ.inc d $$ Hcs Hd Hn with ⟨Hcs, Hd, #Hn'⟩
  icases WalFs.walDiskAt_crash_blank_keep h.W W' h.dir h.γ.inc d hb $$ Hcs Hd with ⟨Hd, Hc⟩
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hm, hsz, hes, hH⟩
  icases Hc with (⟨Ha', -⟩ | ⟨%I, %k, ⟨%hI, -, %hk⟩, Hd'⟩)
  · ileft; iexact Ha'
  · iright
    have hI0 : I = [] := by
      have hl := walImg_length_le hI
      rw [hd0] at hl
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    iexists _
    iframe Hd' Hn'
    ipureintro
    refine ⟨hI0, ?_, hm, hsz⟩
    subst hI0
    simpa using hk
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
