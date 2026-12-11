/-
**`fileutil.TouchDirAll(lg, d)` of an existing directory `d`, over any probe** (FU/fileutil.go:49-85; the `.dir` case of
`fileutil.TouchDirAll.spec`, `touchDir` in `TouchDirAll.lean`, until 2026-12-11 proved there with the probe's resources
fixed): the resource `T` the probe `IsDirWriteable(d)` takes (its triple `hIDW`, to `Q err`) is untouched by the walk
before it (`Exist`, `CheckDirPermission`, the parent's `syncDir`, or on a failed `Stat` the climb, `MkdirAll` and the
`syncDir`s). Post: an error before the probe (`T` given back), or the probe's `Q err` with, where the parent's `syncDir`
ran without error on a directory below its root, the log bound `nl` committed (#92 item 7). Instances: the canonical
spec's `.dir` case (`TouchDirAll.lean`) and `fileutil.TouchDirAll.specTouchDir` (a `.touch` directory,
`TouchDirAllTouchDir.lean`). Lean-first; defs tier.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.path.filepath.Clean
public import Spec.path.filepath.Dir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchLemmas
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas
public import GooseLang.Ext.Fs.TreeSharedCoh
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllLemmas
public import Proof.os.StatNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.os.MkdirAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [bivi : go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

include bivi in
/-- See the file header. -/
theorem fileutil.TouchDirAll.wp_dirG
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
    (lg : Loc) (R : Roots) (J : Ino) (nl : Nat) (d : GoString) (dq : DFrac) (qc : Qp)
    (T : IProp GF) (Q : GoInterface → IProp GF)
    (hIDW : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
        osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R d dq J ∗ osCallPerm (GF := GF) (callKey R d) qc ∗ T }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #d))
      {{ (err : GoInterface), RET #err; Q err }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
        osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗ T ∗ osLogLb nl }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
    {{ (err : GoInterface), RET #err;
        (⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗ T) ∨
        (Q err ∗ (⌜err = interface.nil ∧ FsNoErrAt d ∧ ∀ j, (d, j) ∉ R⌝ -∗ osCommitLb nl)) }} := by
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, HT, #Hnl⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false, Bool.not_false]
  wp_apply wp_verifyAssert_true as -
  icases osPathS_cleanAbs_keep R d dq J $$ Hp with ⟨Hp, %hclean⟩
  -- (#92 item 7) the first `Stat`'s error witnessed: where the file system cannot fail on `d`, `Exist` answers `true`
  have hEx := wp_Exist d
    iprop(osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc)
    (fun err => iprop(osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
      ⌜err ≠ interface.nil → ¬ FsNoErrAt d⌝))
    (by
      iintro %Φ' Hpre HΦ'
      wp_apply os.Stat.wp_dirSW d R J dq qc $$ Hpre as %fi %err ⟨Hp, Hperm, Hor⟩
      iapply HΦ'
      iframe Hp Hperm
      icases Hor with (⟨%fs, %sz, %h1, -⟩ | %h2)
      · ipureintro; intro hne; exact absurd h1.1 hne
      · ipureintro; intro _; exact h2.2)
  wp_apply hEx $$ [Hp Hperm] as %b ⟨%err0, %hb, Hp, Hperm, %hne0⟩
  · iframe; isplitl [] <;> iassumption
  have hbF : b = false → ¬ FsNoErrAt d := fun hbf => hne0 (fun he => by simp [he] at hb; simp [hb] at hbf)
  clear hEx hb hne0
  iunfold osPathS at Hp
  icases Hp with ⟨%rt, %j0, %cs, %hpp, Hs⟩
  obtain ⟨hR, hm, hcs, hd⟩ := hpp
  obtain ⟨rcs, hrcs, hrcsok, hr⟩ := (hR.2.2 _ hm).1
  subst hr hd
  have hkey : callKey R (joinPath (joinPath [] rcs) cs) = callKey R (joinPath [] rcs) :=
    callKey_joinPath hR hm cs
  obtain ⟨full, hfull⟩ : ∃ full, full = rcs ++ cs := ⟨_, rfl⟩
  have hfok : ∀ c ∈ full, NameOk c := by
    intro c hc
    subst hfull
    rcases List.mem_append.1 hc with hc | hc
    · exact hrcsok c hc
    · exact hcs c hc
  have hfne : full ≠ [] := by subst hfull; simp [hrcs]
  have hdfull : joinPath (joinPath [] rcs) cs = os.ancPath full := by
    rw [joinPath_joinPath, ancPath_ne hfne, hfull]
  have hcl : path.cleanModel (joinPath (joinPath [] rcs) cs) = joinPath (joinPath [] rcs) cs :=
    filepath.cleanModel_cleanAbs _ hclean
  cases b
  · have hnF := hbF rfl
    wp_auto
    wp_apply wp_Clean
    iintro %cl %hcl'
    rw [hcl] at hcl'
    subst hcl'
    rw [hdfull]
    have hkey' : callKey R (os.ancPath full) = callKey R (joinPath [] rcs) := hdfull ▸ hkey
    ihave Hperm := osCallPerm_congr _ hkey' $$ Hperm
    wp_auto
    ihave IH : iprop(∃ (k : Nat) (sl : GoSlice),
        "d" ∷ d_ptr ↦ os.ancPath (full.take k) ∗ "created" ∷ created_ptr ↦ sl ∗
        "Hsl" ∷ sl ↦* touchC full (k + 1) ∗ "Hs" ∷ osSpine j0 cs dq J ∗
        "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) qc ∗
        "%hk" ∷ ⌜k ≤ full.length⌝) $$ [d created Hs Hperm]
    · iexists full.length, slice.nil
      rw [List.take_length, touchC_end]
      iframe
      isplitl []
      · iapply ownSlice_nil
      ipureintro; exact Nat.le_refl _
    wp_join iprop(∃ (j : Nat) (sl : GoSlice), created_ptr ↦ sl ∗ sl ↦* touchC full j ∗
        osSpine j0 cs dq J ∗ osCallPerm (callKey R (joinPath [] rcs)) qc ∗ ⌜j ≤ full.length + 1⌝)
      at (App (App (App (Val doFor) _) _) _) with [IH] as ⟨%j, %sl, created, Hsl, Hs, Hperm, %hj⟩
    · wp_for IH
      subst hfull
      wp_apply wp_Exist _ _ _ (wp_statAnc hStatAbove R rcs cs j0 J dq qc k hR hm hrcs hcs hk)
        $$ [Hs Hperm] as %b ⟨%err, %hb, Hs, Hperm⟩
      · iframe; isplitl [] <;> iassumption
      cases b with
      | true =>
        simp only [Bool.not_true]
        rw [if_neg (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
          if_pos (by simp)]
        isplitr
        · itrivial
        iexists k + 1, sl
        iframe
        ipureintro; omega
      | false =>
        simp only [Bool.not_false]
        rw [if_pos (by simp)]
        wp_auto
        wp_apply wp_slice_literal (V := GoString) [os.ancPath ((rcs ++ cs).take k)]
        isplitr
        · ipureintro; rfl
        iintro %jsl ⟨Hjsl, Hcap⟩
        wp_auto
        wp_apply wp_slice_append _ [os.ancPath ((rcs ++ cs).take k)] sl (touchC (rcs ++ cs) (k + 1))
          (DFrac.own 1) $$ [Hjsl Hcap Hsl] as %s' ⟨Hs', -, -⟩
        · iframe
        rw [List.singleton_append, ← touchC_cons (rcs ++ cs) k hk]
        wp_apply wp_Dir (os.ancPath ((rcs ++ cs).take k))
        iintro %dr %hdr
        rw [dir_take (rcs ++ cs) hfok k hk] at hdr
        subst hdr
        wp_auto
        by_cases hk0 : k = 0
        · subst hk0
          rw [decide_eq_true (by rfl)]
          wp_auto
          iapply wp_for_post_break
          isplitr
          · ipureintro; rfl
          iexists 0, s'
          iframe
          ipureintro; omega
        · have hne := dir_take_ne (rcs ++ cs) hfok k (by omega) hk
          rw [dir_take (rcs ++ cs) hfok k hk] at hne
          rw [decide_eq_false hne]
          wp_auto
          wp_for_post
          wp_apply wp_Dir (os.ancPath ((rcs ++ cs).take k))
          iintro %dr %hdr
          rw [dir_take (rcs ++ cs) hfok k hk] at hdr
          subst hdr
          wp_auto
          iexists k - 1, s'
          rw [show k - 1 + 1 = k by omega]
          iframe
          ipureintro; omega
    rw [← hdfull]
    try wp_auto
    -- `wp_spineS` is stated over `os.MkdirAll` (`@! os.MkdirAll`, go-models-rest), not `go!"os.MkdirAll"`
    try rw [show (go!"os.MkdirAll" : GoString) = os.MkdirAll from rfl]
    wp_apply os.MkdirAll.wp_spineS (joinPath [] rcs) j0 (W32 448) R dq qc hR hm cs J hcs (by decide) $$ [Hs Hperm]
      as %err ⟨Hs, Hperm, #Hfe⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    cases err with
    | ok e =>
      wp_auto
      iapply HΦ
      ileft
      ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
      iframe Hp Hperm HT
      isplitr
      · ipureintro; intro hc; cases hc
      iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
    | nil =>
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    have hCl := touchC_length full j
    wp_auto
    ihave IH : iprop(∃ (i : w64) (dv : GoString),
        "i" ∷ i_ptr ↦ i ∗ "d" ∷ d_ptr ↦ dv ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗
        "Hs" ∷ osSpine j0 cs dq J ∗ "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) qc ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ (touchC full j).length⌝) $$ [i d err Hs Hperm]
    · iexists W64 0, _
      iframe
      ipureintro
      refine ⟨by decide, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl]; omega
    wp_for IH
    obtain ⟨hi0, hil⟩ := Hi
    wp_if_destruct
    · have Hlt : sint.nat i < (touchC full j).length := by rw [Hlen.1]; word
      have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi0, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      have He : (touchC full j)[(sint.Z i).toNat]? = some (os.ancPath (full.take (j + sint.nat i))) := by
        rw [show (sint.Z i).toNat = sint.nat i by word, List.getElem?_eq_getElem Hlt, touchC_get]
      have hji : j + sint.nat i ≤ full.length := by omega
      wp_apply wp_load_slice_index sl (sint.Z i) _ (DFrac.own 1) _ hi0 $$ [Hsl] as Hsl
      · iframe; ipureintro; exact He
      wp_apply wp_Dir (os.ancPath (full.take (j + sint.nat i)))
      iintro %dr %hdr
      rw [dir_take full hfok _ hji] at hdr
      subst hdr
      have hk' : j + sint.nat i - 1 ≤ (rcs ++ cs).length := by subst hfull; omega
      rw [hfull]
      wp_apply wp_syncDirAnc hSync hSyncAbove R rcs cs j0 J dq qc nl (j + sint.nat i - 1)
        hR hm hrcs hcs hk' $$ [Hs Hperm] as %e ⟨#Hfe, Hs, Hperm, -⟩
      · iframe; iframe #
      rw [← hfull]
      cases e with
      | ok e =>
        wp_auto
        wp_for_post
        iapply HΦ
        ileft
        ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
        ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
        iframe Hp Hperm HT
        isplitr
        · ipureintro; intro hc; cases hc
        iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
      | nil =>
        wp_auto
        wp_for_post
        iframe
        iexists i + W64 1, _
        iframe
        have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        rw [hi1]
        ipureintro
        refine ⟨by word, by omega⟩
    · ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
      try wp_auto
      wp_apply hIDW $$ [Hp Hperm HT] as %err HQ
      · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
      (try wp_auto)
      iapply HΦ
      iright
      iframe HQ
      iintro %hc; exact absurd hc.2.1 hnF
  · wp_auto
    ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
    wp_apply wp_CheckDirPermission _ _ R J dq qc $$ [Hp Hperm] as %err1 ⟨Hp, Hperm⟩
    · iframe; isplitl [] <;> iassumption
    try wp_auto
    wp_join at next with [err lg]
    · cases err1 with
      | nil => wp_auto; wp_join_done
      | ok e1 =>
      wp_auto
      wp_apply wp_ZError _ as %f -
      try wp_auto
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply wp_Warn
      · iexact Hlg
      wp_join_done
    wp_apply wp_Clean
    iintro %c %hc
    rw [hc, hcl]
    wp_apply wp_Dir
    iintro %dr %hdr
    rw [hdfull] at hdr
    rw [show os.ancPath full = os.ancPath (full.take full.length) by rw [List.take_length]] at hdr
    rw [dir_take full hfok _ (Nat.le_refl _)] at hdr
    subst hdr
    icases (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).1 $$ Hp with Hs
    ihave Hperm := osCallPerm_congr _ hkey $$ Hperm
    subst hfull
    wp_apply wp_syncDirAnc hSync hSyncAbove R rcs cs j0 J dq qc nl ((rcs ++ cs).length - 1)
      hR hm hrcs hcs (by omega) $$ [Hs Hperm] as %e ⟨#Hfe, Hs, Hperm, Hcm⟩
    · iframe; iframe #
    ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
    ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs dq J hR hm hcs).2 $$ Hs
    cases e with
    | ok e =>
      wp_auto
      iapply HΦ
      ileft
      iframe Hp Hperm HT
      isplitr
      · ipureintro; intro hc; cases hc
      iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
    | nil =>
      -- (#92 item 7) the parent's `syncDir` committed `nl`, where `d` is below its root (not a root itself)
      ihave Hw : iprop(⌜∀ j, (joinPath (joinPath [] rcs) cs, j) ∉ R⌝ -∗ osCommitLb nl) $$ [Hcm]
      · iintro %hnr
        by_cases hcs0 : cs = []
        · subst hcs0
          exact absurd hm (by simpa [joinPath] using hnr j0)
        · have hk : rcs.length ≤ (rcs ++ cs).length - 1 := by
            have := List.length_pos_iff.2 hcs0; simp only [List.length_append]; omega
          icases Hcm $$ %hk with (%hne | ⟨-, #Hc⟩)
          · exact absurd rfl hne
          · iexact Hc
      wp_auto
      wp_apply hIDW $$ [Hp Hperm HT] as %err HQ
      · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
      (try wp_auto)
      iapply HΦ
      iright
      iframe HQ
      iintro %hc
      iapply Hw
      ipureintro; exact hc.2.2

end proof

end EtcdGrove
end Perennial
