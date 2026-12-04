/- Lean-first (no Rocq counterpart).

# F0's WAL half: the WAL directory of a first start's keep slot across a crash (B4 S15, 2026-12-04)

`notes/etcd-crash-b4.md` §8 (the row "`wal.bootResLeftD cfg`, WAL half"): a crash of a first start before
`newRaftNode` (`memberFirstCrashF0.law`) finds the slot's WAL row `walNoSaveF h blank` (`SrvKeep.lean`). Across the
crash (`walCrashWal`, from `walInv_crash` at the slot's `srvWalKeep h`), the new generation's WAL directory `h.dir`,
at incarnation `0`, holds no WAL, or (only at `blank = true`) a blank WAL: any crash image of a blank one
(`walDiskAt_crash_blank_keep`, the row's left arm), or, from the opened WAL at `Create`'s history (the row's right
arm, `walHistH_crash_blank`), the WAL with the empty history, nothing purged, `h`'s metadata, sized.

What is still missing for `wal.bootResLeftD`'s WAL area (`walAreaFreshA`/`walAreaBlankA` at the new generation):
the area's invariant and resources at `W'` (`walBootCrash` over `crashRest_treeS'`'s claims), and for the blank
case `walFilesR`'s facts: the left arm says nothing of the WAL's metadata, sizing or history beyond `walBlank`, and
`walFilesR`'s not-torn wand `□ (walTornI h.dir 0 -∗ False)` has no source at a new generation (the torn
incarnations' authority is inside `walInv`, and nothing persistent excludes a later `walTornRes_insert`); see
`notes/etcd-crash-b4.md`, START HERE (S15).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsHBlank

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section walCrash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **F0's WAL half** (B4 S15; B4 S16: one blank case, `walNoSaveD`): from the crash view to the new generation's
WAL names `W'` and the slot's WAL row `walNoSaveF h blank`, the new generation's WAL directory `h.dir` at
incarnation `0`: no WAL; or, at `blank = true`, a WAL `Create` wrote with nothing saved to it (the empty history,
nothing purged, a server's metadata, sized), from either arm of the row. -/
theorem memberFirst_walCrash (h : WalH GF) (W' : WalFs.WalGS GF) (blank : Bool) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walNoSaveF h blank ⊢
      WalFs.walAbsentI (W := W') h.dir 0 ∨
      (⌜blank = true⌝ ∗ ∃ d' : WalDur, WalFs.walDiskAtI (W := W') h.dir 0 d' ∗ ⌜walNoSaveD d'⌝) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walNoSaveF
  iintro ⟨Hcs, (⟨%i, %o, Hd, %ho⟩ | ⟨Hh, %hb⟩)⟩
  · cases o with
    | none =>
      have e1 : WalFs.walDirIsI (W := h.W) h.dir i none = WalFs.walAbsentI (W := h.W) h.dir i := rfl
      irevert Hd; rw [e1]; iintro Hd
      icases WalFs.walAbsent_crash_keep h.W W' h.dir i $$ Hcs Hd with ⟨-, Ha⟩
      ileft; iexact Ha
    | some d =>
      obtain ⟨hd, hb⟩ := ho d rfl
      have e1 : WalFs.walDirIsI (W := h.W) h.dir i (some d) = WalFs.walDiskAtI (W := h.W) h.dir i d := rfl
      irevert Hd; rw [e1]; iintro Hd
      have hbl : WalFs.walBlank (d.H.map WalOpG.toM) := by
        rw [hd.1]; intro o ho; cases ho
      icases WalFs.walDiskAt_crash_blank_keep h.W W' h.dir i d hbl $$ Hcs Hd with
        ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, ⟨%hI, -, %hk⟩, Hd'⟩)⟩
      · ileft; iexact Ha
      · iright
        isplitr
        · ipureintro; exact hb
        iexists _
        iframe Hd'
        ipureintro
        have hI0 : I = [] := by
          have hl := walImg_length_le hI
          rw [hd.1] at hl
          exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
        subst hI0
        refine ⟨rfl, ?_, hd.2.2.1, hd.2.2.2⟩
        simpa using hk
  · obtain ⟨hb, hmd⟩ := hb
    icases walHistH_crash_blank h W' $$ [Hcs Hh] with ⟨-, (Ha | ⟨%d', Hd, %hd⟩)⟩
    · iframe Hcs Hh
    · ileft; iexact Ha
    · iright
      isplitr
      · ipureintro; exact hb
      iexists d'
      iframe Hd
      ipureintro
      obtain ⟨id, cid, hm⟩ := hmd
      exact ⟨hd.1, hd.2.1, ⟨id, cid, hd.2.2.1.trans hm⟩, hd.2.2.2⟩

end walCrash

end EtcdGrove
end Perennial

end
