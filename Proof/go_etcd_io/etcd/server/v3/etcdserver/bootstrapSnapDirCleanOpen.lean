/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapDirCleanOpen.lean` (2026-12-28): `TouchDirAll` and
`RemoveMatchFile` over the directory a graceful restart pinned from its shares (`snapDirPinG`), a pin
(`snapPinG_openLaw`), so `snapSteps.bootstrapSnapDirClean.touch_holdsP` and `remove_holdsP` apply. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirCleanOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRemoveMatch

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs snapSteps

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions]

/-- Without the file extension's instances the pinned handle is `False` (its leftover `.touch` ownership is an
`onFs`). -/
theorem snapDirPinG_noFs (h0 : backend.theFs GF = none) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    snapDirPinG (GF := GF) sd γd img Rm ⊢ False := by
  unfold snapDirPinG snapTouchOwn backend.onFs
  rw [h0]
  iintro ⟨%γh, %J, %h, -, Ht⟩
  iexact Ht

theorem bootstrapSnapDirCleanOpen.wp_proof
    (wp_Exist : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_CheckDirPermission : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission.spec (GF := GF) (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hSync : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specErr errReadable (GF := GF) (hG := hG))
    (hSyncAbove : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRootErr errReadable (GF := GF) (hG := hG))
    (hStatAbove : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Stat.specAboveRoot (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_Close : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Close.specErr errReadable (GF := GF) (hG := hG))
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG))
    (wp_ZString : zap.String.spec (GF := GF) (hG := hG))
    (wp_LError : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    bootstrapSnapDirCleanOpen.spec (GF := GF) (hG := hG) := by
  rcases hfs : backend.theFs GF with _ | c
  · -- no file extension: the handle is `False`
    refine ⟨fun lg sd γd img Rm => ?_, fun lg sd γd img Rm mf => ?_⟩
    · iintro %Φ ⟨-, -, -, Hpre, -⟩ -
      iexfalso
      iapply snapDirPinG_noFs hfs $$ Hpre
    · iintro %Φ ⟨-, -, ⟨Hpre, -⟩, -⟩ -
      iexfalso
      iapply snapDirPinG_noFs hfs $$ Hpre
  obtain ⟨S, ok, has, ne⟩ := c
  letI := S; letI := ok; letI := has; letI := ne
  refine ⟨fun lg sd γd img Rm => ?_, fun lg sd γd img Rm mf => ?_⟩
  · iintro %Φ ⟨#Hpkg, #Hz, Hab, Hd, %hlen⟩ HΦ
    iunfold snapDirPinG at Hd
    icases Hd with ⟨%γh, Hd⟩
    wp_apply (snapSteps.bootstrapSnapDirClean.touch_holdsP wp_Exist wp_Clean wp_Dir wp_CheckDirPermission wp_ZError
        wp_Warn hSync hSyncAbove hStatAbove wp_Join wp_Abs wp_Close lg sd snapDirN (snapPinG sd γd γh img Rm)
        (snapPinG_openLaw sd γd γh img Rm)
        iprop(∃ (J : Fs.Ino) (h : Fs.NamesH), snapPinG sd γd γh img Rm J h ∗ snapTouchOwn h) .rfl)
      $$ [Hd Hab] as %err ⟨#Hrd, Hd, %hl⟩
    · iframe Hab Hd
      (repeat' isplitl []) <;> (first | iassumption | iPkgInit | (ipureintro; exact hlen))
    iapply HΦ
    iframe Hrd
    isplitl
    · iunfold snapDirPinG; iexists γh; iexact Hd
    ipureintro; exact hl
  · iintro %Φ ⟨#Hpkg, #Hz, ⟨Hd, %hlen⟩, #Hmf⟩ HΦ
    iunfold snapDirPinG at Hd
    icases Hd with ⟨%γh, Hd⟩
    wp_apply (snapSteps.bootstrapSnapDirClean.remove_holdsP wp_Exist wp_Strings wp_Ext wp_Join wp_Errorf wp_ZString
        wp_ZError wp_LError lg sd snapDirN (snapPinG sd γd γh img Rm) (snapPinG_openLaw sd γd γh img Rm)
        iprop(∃ (J : Fs.Ino) (h : Fs.NamesH), snapPinG sd γd γh img Rm J h ∗ snapTouchOwn h) .rfl mf)
      $$ [Hd] as %err ⟨Hd, %hl⟩
    · iframe Hd
      (repeat' isplitl []) <;> (first | iassumption | iPkgInit | (ipureintro; exact hlen))
    iapply HΦ
    isplitl
    · iunfold snapDirPinG; iexists γh; iexact Hd
    ipureintro; exact hl

end proof

end EtcdGrove
end Perennial
