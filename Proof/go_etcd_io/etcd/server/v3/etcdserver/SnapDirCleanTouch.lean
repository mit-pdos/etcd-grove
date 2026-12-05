/-
**`bootstrapSnapDirClean.spec`'s first triple: `TouchDirAll(lg, sd)` over the prefix's handle** (F1 option 2, phase B,
2026-12-04): `fileutil.TouchDirAll.wp_gen` (`SnapDirTouchAll.lean`) with the probe `IsDirWriteable(sd)` under the
pinned claim (`fileutil.IsDirWriteable.wp_snapPin`, `SnapDirProbe.lean`); the directory's spine, call permission and a
log bound out of the pinned invariant (`snapPin_shares`), the handle (`snapDirPre`, `snapDirPre_pin`) rebuilt at the
history the probe leaves. Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirTouchAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirProbe

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions]

theorem snapTouchOwn_to (h : NamesH) : snapTouchOwn (GF := GF) h ⊢ touchOwn h := by
  rw [snapTouchOwn_eq]

theorem snapTouchOwn_of (h : NamesH) : touchOwn (GF := GF) h ⊢ snapTouchOwn h := by
  rw [snapTouchOwn_eq]

/-- See the file header. -/
theorem bootstrapSnapDirClean.touch_holds
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_CheckDirPermission : go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission.spec (GF := GF)
      (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG))
    (hSyncAbove : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.spec (GF := GF) (hG := hG))
    (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        backend.onFs Fs.osAboveInv ∗
        iprop(snapDirPre sd γd img Rm ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #sd))
    {{ (err : GoInterface), RET #err;
        iprop(snapDirPre sd γd img Rm ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) }} := by
  rw [backend.onFs_eq]
  wp_start_folded as ⟨#Hlg, #Hab, Hpre, %hlen⟩
  icases (snapDirPre_pin sd γd img Rm).1 $$ Hpre with ⟨%J, %h, Hpin, Hto⟩
  ihave Hto := snapTouchOwn_to h $$ Hto
  wp_apply (fileutil.TouchDirAll.wp_gen wp_Exist wp_Clean wp_Dir wp_CheckDirPermission wp_ZError wp_Warn
      hSync hSyncAbove hStatAbove lg sd J iprop(snapPin sd γd img Rm J h ∗ touchOwn h)
      (fun _ => iprop(∃ hc, snapPin sd γd img Rm J hc ∗ touchOwn hc))
      (fileutil.IsDirWriteable.wp_snapPin wp_Join wp_Abs wp_Close sd γd img Rm J h hlen))
    $$ [Hpin Hto] as %err Hpost
  · isplitl []
    · iexact Hlg
    isplitl []
    · iexact Hab
    iintro Hlc
    imod snapPin_shares sd γd img Rm J h ⊤ CoPset.subseteq_top osShN_snapDirN' $$ Hlc Hpin
      with ⟨Hpin, #Hlb, %R, %q, %qc, %n, #Hinv, #Hsi, Hp, Hperm, -, -⟩
    imodintro
    iexists R, DFrac.own q, qc, h.next
    iframe Hp Hperm
    isplitl []
    · iexact Hinv
    isplitl []
    · iexact Hsi
    isplitl []
    · iexact Hlb
    isplitl [Hpin]
    · iexact Hpin
    iexact Hto
  iapply HΦ
  isplitl
  · icases Hpost with (⟨Hpin, Hto⟩ | ⟨%hc, Hpin, Hto⟩)
    · ihave Hto := snapTouchOwn_of h $$ Hto
      iapply (snapDirPre_pin sd γd img Rm).2
      iexists J, h
      iframe
    · ihave Hto := snapTouchOwn_of hc $$ Hto
      iapply (snapDirPre_pin sd γd img Rm).2
      iexists J, hc
      iframe
  ipureintro; exact hlen

end proof

end snapSteps
end EtcdGrove
end Perennial

end
