/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__cleanupTmpDB.lean` (landing 2a). `tmpdb.Close()`
at bbolt's holder `tok` (the closer token alone) or `closed` (the database closed already), then `os.RemoveAll(d/bn)` (`specSubS`, no claims below: the
name holds no directory), each error logged. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__cleanupTmpDB
public import Spec.go_etcd_io.bbolt.DB__Close
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- No claims below a name holding no directory. -/
private theorem ct_subCover (h : NamesH) (bn : GoString) (hnd : ∀ J, h.cur !! bn ≠ some (.dir J)) :
    SubCover [] (h.cur !! bn) := by
  intro J hJ
  exact absurd hJ (hnd J)

private theorem ct_ranked : ClRanked [] := ⟨fun _ => 0, fun c hc => by simp at hc⟩

theorem backend.backend.cleanupTmpDB.wp_proof
    (hClose : bbolt.DB.Close.spec (GF := GF) (hG := hG))
    (hRemoveAll : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.RemoveAll.specSubS (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ZErr : zap.Error.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    backend.backend.cleanupTmpDB.spec (GF := GF) (hG := hG) := by
  intro _ _ _ b lg tmpdb γt i d bn j R qd h hbn hnd
  wp_start as ⟨#Hlg, #Hlgok, #Hit, #Hino, Hcl, #Hos, #Hsh, Hp, Hn, Hperm⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  -- the holder: the closer token (`tok`), or the database closed already (`closed`)
  ihave Hhd : (∃ hd : bbolt.CloseHold GF, bbolt.closeTok hd γt ∗ bbolt.closeHold hd γt i ∅) $$ [Hcl]
  · icases Hcl with (Hcl | Hcl)
    · iexists bbolt.CloseHold.tok
      simp only [bbolt.closeTok, bbolt.closeHold]
      isplitl [Hcl]
      · iexact Hcl
      · iempintro
    · iexists bbolt.CloseHold.closed
      simp only [bbolt.closeTok, bbolt.closeHold]
      isplitl [Hcl]
      · iexact Hcl
      · iempintro
  icases Hhd with ⟨%hd, Hcl, Hch⟩
  wp_auto
  wp_apply (hClose hd tmpdb γt i ∅) $$ [$Hit $Hino $Hcl $Hch] as %cerr -
  ihave Hcl0 : osClaimsW (GF := GF) [] $$ []
  · iunfold osClaimsW; iapply BigSepL.bigSepL_nil.2; iempintro
  try wp_auto
  rcases cerr with ei | _
  · try wp_auto
    wp_apply h_String _ _ as %f1 -
    try wp_auto
    wp_apply h_ZErr _ as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    try wp_auto
    wp_apply h_Error
    · iexact Hlgok
    try wp_auto
    try wp_auto
    wp_apply (hRemoveAll d bn j R qd h [] hbn (ct_subCover h bn hnd) ct_ranked) $$ [$Hos $Hsh $Hp $Hn $Hperm $Hcl0]
      as %rerr ⟨Hp, Hperm, Hr, -⟩
    icases Hr with ⟨%h', %cl', Hn, -, %Hsub⟩
    try wp_auto
    rcases rerr with ei2 | _
    · try wp_auto
      wp_apply h_String _ _ as %f1 -
      try wp_auto
      wp_apply h_ZErr _ as %f2 -
      try wp_auto
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply h_Error
      · iexact Hlgok
      try wp_auto
      try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn
      ipureintro
      exact Hsub.1
    · try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn
      ipureintro
      exact Hsub.1
  · try wp_auto
    wp_apply (hRemoveAll d bn j R qd h [] hbn (ct_subCover h bn hnd) ct_ranked) $$ [$Hos $Hsh $Hp $Hn $Hperm $Hcl0]
      as %rerr ⟨Hp, Hperm, Hr, -⟩
    icases Hr with ⟨%h', %cl', Hn, -, %Hsub⟩
    try wp_auto
    rcases rerr with ei2 | _
    · try wp_auto
      wp_apply h_String _ _ as %f1 -
      try wp_auto
      wp_apply h_ZErr _ as %f2 -
      try wp_auto
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply h_Error
      · iexact Hlgok
      try wp_auto
      try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn
      ipureintro
      exact Hsub.1
    · try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn
      ipureintro
      exact Hsub.1

end proof

end EtcdGrove
end Perennial
