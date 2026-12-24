/-
**`fileutil.IsDirWriteable` of the snapshot directory under its pinned claim** (F1 option 2, phase B, 2026-12-04; for
`bootstrapSnapDirClean.spec`'s `TouchDirAll`): the shape of `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteable.lean`'s
proof (until 2026-12-08 `IsDirWriteableFile.lean`'s, folded in, hNS H7 N2-os item 5), over `os.WriteFile.wp_proofSnapTouch` (`SnapDirTouch.lean`) and `os.Remove.wp_proofSnapPin` (`SnapDirRemove.lean`):
`sd`'s spine and call permission out of the pinned invariant (`snapPin_shares`, a later credit from the call's first
steps), `.touch` written empty (created, or a leftover truncated), then, on success, removed. The prefix's ownership
of a leftover `.touch` (`touchOwn`) holds after: nothing there, or the file held whole. Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirTouch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRemove
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas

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
-- (row 6b-2) the caller's publication capability, carried by the prefix's handle
variable {C : IProp GF}
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions]

/-- See the file header. -/
theorem fileutil.IsDirWriteable.wp_proofSnapPin
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.specErr errReadable (GF := GF) (hG := hG))
    (sd : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P) (J : Ino) (h : NamesH)
    (hlen : sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        P J h ∗ touchOwn h }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #sd))
    {{ (err : GoInterface), RET #err; errReadableOrNil err ∗ ∃ hc, P J hc ∗ touchOwn hc }} := by
  wp_start as ⟨Hpin, Hto⟩
  wp_auto_lc 1
  iapply (wp_pin_shares _ _ rfl sd N P hP J h) $$ Hlc1 Hpin
  iintro Hpin #Hlb ⟨%R, %q, %qc, %n, #Hinv, #Hsi, Hp, Hperm, -, -⟩
  icases osPathS_cleanAbs_keep R sd (DFrac.own q) J $$ Hp with ⟨Hp, %hclean⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [sd, go!".touch"]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ [sd, go!".touch"] _ (by simp [_root_.Perennial.strings.joinMax] at hlen ⊢; omega)
    $$ [$Hjsl] as %pth ⟨%hpth, -⟩
  rw [join_child hclean touch_nameOk] at hpth
  subst hpth
  (try wp_auto)
  wp_apply wp_Abs (child sd go!".touch") (child_head hclean)
  rw [abs_child hclean touch_nameOk]
  (try wp_auto)
  wp_apply wp_string_to_bytes ([] : GoString) as %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply os.WriteFile.wp_proofSnapTouch wp_Close sd sl (DFrac.own 1) (W32 384) N P hP J h R (DFrac.own q) qc
      (by decide)
    $$ [Hp Hperm Hpin Hto Hsl] as %err ⟨#Hrd, Hp, Hperm, %hc, Hpin, #Hlbc, Hto, %hok⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  cases err with
  | ok e =>
    (try wp_auto)
    iapply HΦ
    isplitr
    · iexact Hrd
    iexists hc
    iframe
  | nil =>
    obtain ⟨i, hi⟩ := hok rfl
    wp_auto
    wp_apply os.Remove.wp_proofSnapPin sd go!".touch" N P hP J hc R (DFrac.own q) qc touch_nameOk' touch_Nsd
        (fun J' h' => by rw [hi] at h'; cases h') $$ [Hp Hperm Hpin]
      as %e ⟨#Hrd2, Hp, Hperm, %hc2, Hpin, #Hlb2, %hrm⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    (try wp_auto)
    iapply HΦ
    isplitr
    · iexact Hrd2
    iexists hc2
    isplitl [Hpin]
    · iexact Hpin
    try unfold touchOwn
    try iunfold touchOwn at Hto
    icases Hto with (%hnf | ⟨%i', %hi', Htr⟩)
    · exact absurd hi (hnf i)
    rcases hrm.2.1 with h1 | h1
    · iright; iexists i'
      isplitr
      · ipureintro; rw [h1]; exact hi'
      iexact Htr
    · ileft; ipureintro; intro i0 h0; rw [h1] at h0; cases h0

end proof

end snapSteps
end EtcdGrove
end Perennial

end
