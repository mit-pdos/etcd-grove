/-
(bootstrap restart S5, 2026-12-03, seventh session; #34's restart plan, `notes/bootstrap-restart-s5.md`) **`bootstrap`'s
two probes of the WAL on a restart's files**: `wal.Exist(cfg.WALDir())` and `wal.Unsaved(cfg.Logger, cfg.WALDir())`
(the fork's `bootstrap`, the `haveWAL` branch), over the files a crash leaves (`walFilesRT`, nothing purged, maybe
torn) and the area's share (`walAreaHeld`), derived from the proved WAL specs at the files' area's instances (as
`wal.ValidSnapshotEntries.specFilesR_of_spec`). On files whose commit is above `0` (the restart's: `0 < bootLen ≤
σ.commit`) `Exist` answers `true` (a `false` answer means no WAL or an empty unnamed one, whose history is blank) and
`Unsaved` does not answer `true` (`true` only on a blank history, `walFilesFactsC_not_blank`). (Eighth session) Stated
for any form of the files that opens and closes at one incarnation (`walFilesOpens`: `walFilesRT`, `walFilesR`), so that
the probes give the form back for `bootstrapBackend`. Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartUnsaved
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The area's call key is the WAL directory's (`a.dir` is `a.r/wal`). -/
theorem walArea_callKey_dir (a : WalA GF) (hia : WalFs.InArea a.r a.dir go!"wal")
    (hkc : ∀ b, Fs.callKey a.R (Fs.child a.r b) = Fs.callKey a.R a.r) :
    Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
  obtain ⟨-, hd⟩ := hia
  have := hkc go!"wal"
  unfold Fs.child at this
  rw [hd]; simpa [slashB, List.append_assoc] using this

/-- **`Exist(a.dir)` on a restart's files**: `true`, the files and the share back. -/
theorem wal.Exist.wp_filesFw
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (hFw : walFilesOpens Fw)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hc : 0 < σ.commit) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        Fw a id cid σ Hs ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #a.dir))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ Fw a id cid σ Hs ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hfiles, Harea⟩ HΦ
  icases hFw a id cid σ Hs $$ Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf, Hcl⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw := walArea_callKey_dir a hia hkc
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  ihave Hau := wal.Exist.au_nc a.dir i _ $$ Hau
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i hia hnm)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, %hb, -⟩
  · iframe; iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  iapply HΦ
  isplitr
  · ipureintro
    cases b with
    | true => rfl
    | false =>
      exfalso
      rcases hb rfl with h0 | ⟨d', hd', hH, -⟩
      · rw [ho] at h0; cases h0
      · rw [ho] at hd'; cases hd'
        exact walFilesFactsC_not_blank hf.1 hc (by rw [hH]; intro o ho'; simp at ho')
  isplitl [Hdisk Htok Hcp1 Hcl]
  · iapply Hcl $$ Hdisk Htok Hcp1
  iunfold walAreaHeld
  iframe; iframe #
  try (ipureintro; exact har)

/-- **`Unsaved(lg, a.dir)` on a restart's files**: not `true`, the files and the share back. -/
theorem wal.Unsaved.wp_filesFw
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (hFw : walFilesOpens Fw)
    (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r)
    (hc : 0 < σ.commit) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        Fw a id cid σ Hs ∗ walAreaHeld a qp }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
        ⌜b = false⌝ ∗ Fw a id cid σ Hs ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hfiles, Harea⟩ HΦ
  icases hFw a id cid σ Hs $$ Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf, Hcl⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw := walArea_callKey_dir a hia hkc
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
  wp_apply (hUn lg a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i false hia hnm hca a.fits)
    $$ [Hpath Hres Hcp Htok Hau] as %b %err ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, %hb, -⟩
  · iframe; iframe #
    simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  iapply HΦ
  isplitr
  · ipureintro
    cases b with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨-, d', hd', hbl⟩ := hb rfl
      rw [ho] at hd'; cases hd'
      exact walFilesFactsC_not_blank hf.1 hc hbl
  isplitl [Hdisk Htok Hcp1 Hcl]
  · iapply Hcl $$ Hdisk Htok Hcp1
  iunfold walAreaHeld
  iframe; iframe #
  try (ipureintro; exact har)

end spec

end EtcdGrove
end Perennial
