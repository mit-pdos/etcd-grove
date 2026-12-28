/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapDirClean.lean` (F1 option 2, phase B, 2026-12-04):
its two triples, `TouchDirAll` (`snapSteps.bootstrapSnapDirClean.touch_holds`, `SnapDirCleanTouch.lean`) and
`RemoveMatchFile` (`snapSteps.bootstrapSnapDirClean.remove_holds`, `SnapDirRemoveMatch.lean`), at the program's file
extension instances: the handle's leftover `.touch` ownership (`snapTouchOwn`, an `onFs`) is `False` without them.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirClean
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRemoveMatch

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
-- (row 6b-2) the caller's publication capability, carried by the prefix's handle
variable {C : IProp GF}
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions]

/-- Without the file extension's instances the prefix's handle is `False` (its leftover `.touch` ownership is an
`onFs`). -/
theorem snapDirPre_noFs (h0 : backend.theFs GF = none) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    snapDirPre (GF := GF) sd γd img Rm C ⊢ False := by
  unfold snapDirPre snapTouchOwn backend.onFs
  rw [h0]
  iintro ⟨%γt, %γk, %γl, %γh, %J, %h, -, -, -, Ht, -⟩
  iexact Ht

theorem bootstrapSnapDirClean.wp_proof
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
    bootstrapSnapDirClean.spec (GF := GF) (hG := hG) := by
  intro C
  rcases hfs : backend.theFs GF with _ | c
  · -- no file extension: the handle is `False`
    refine ⟨fun lg sd γd img Rm => ?_, fun lg sd γd img Rm mf => ?_⟩
    · iintro %Φ ⟨-, -, -, Hpre, -⟩ -
      iexfalso
      iapply snapDirPre_noFs hfs $$ Hpre
    · iintro %Φ ⟨-, -, ⟨Hpre, -⟩, -⟩ -
      iexfalso
      iapply snapDirPre_noFs hfs $$ Hpre
  obtain ⟨S, ok, has, ne⟩ := c
  letI := S; letI := ok; letI := has; letI := ne
  refine ⟨fun lg sd γd img Rm => ?_, fun lg sd γd img Rm mf => ?_⟩
  · exact snapSteps.bootstrapSnapDirClean.touch_holds wp_Exist wp_Clean wp_Dir wp_CheckDirPermission wp_ZError
      wp_Warn hSync hSyncAbove hStatAbove wp_Join wp_Abs wp_Close lg sd γd img Rm
  · exact snapSteps.bootstrapSnapDirClean.remove_holds wp_Exist wp_Strings wp_Ext wp_Join wp_Errorf wp_ZString
      wp_ZError wp_LError lg sd γd img Rm mf

end proof

end EtcdGrove
end Perennial
