/-
**The file a closed database gives back** (session bbolt-inv, `DB.Close_own.spec`): the page-cache
bytes `Close` holds once it has taken the store's slots (`store_close`), the writer side's `W` slots
(`wBytes`) and the metas (`metaOsBytes`, the writer side's), as one
run of the file's bytes from offset 0, whose values are `closeBytes` (`Inv/CloseImage`): the file
is whole pages (`wdbOK`), each slot one of the three.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.CloseImage
public import Proof.go_etcd_io.bbolt.Open.CloseMapDefs
public import Proof.go_etcd_io.bbolt.Mmap.RemapBase
public import Proof.go_etcd_io.bbolt.Mmap.Cells
public import Proof.go_etcd_io.bbolt.Mmap.RemapCells
public import Proof.go_etcd_io.bbolt.Commit.MetaBytes
public import Proof.go_etcd_io.bbolt.Open.Close
public import Proof.go_etcd_io.bbolt.Mmap.MunmapNoErr
public import Spec.os.File__Close
public import Spec.syscall.Flock
public import Proof.go_etcd_io.bbolt.Open.CloseBytes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt



section closeM
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem closeMapResM_res (p : BFile) (C : CommitSt) (L : List (Nat × Nat)) (m : OsMeta)
    (ms : MapSt) : closeMapResM (GF := GF) p C L m ms ⊢ closeMapRes p ms := by
  rcases ms with _ | ⟨b, l⟩
  · simp only [closeMapResM, closeMapRes]; exact .rfl
  · simp only [closeMapResM, closeMapRes]
    iintro ⟨%h, #Hinv, Hm, %vf, Hc⟩
    iexists C, L, m, vf
    iframe
    isplitr
    · ipureintro; exact h
    iexact Hinv

/-- `db.munmap()` of what `close` unmaps, with no error: the fields cleared, the `OsMeta` back. -/
theorem DB.munmap.wp_closeResNoErrM (hMunmap : DB.munmap.specNoErr (GF := GF) (hG := hG))
    (hne : FsNoErr) (db : Loc) (lg : GoInterface) (ms : MapSt) (p : BFile) (C : CommitSt)
    (L : List (Nat × Nat)) (m : OsMeta) (hdb : db ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
        db.[DB, go!"logger"] ↦□ lg ∗ boltLogger lg ∗
        mapFields db (DFrac.own 1) ms ∗ db.[DB, go!"datasz"] ↦ W64 (mapLen ms : Int) ∗
        closeMapResM p C L m ms }}
      (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"munmap")) (Val #()))
    {{ RET #(interface.nil : GoInterface); mapFields db (DFrac.own 1) (none : MapSt) ∗
        db.[DB, go!"datasz"] ↦ W64 0 ∗ closeMapBack p C L m ms }} := by
  iintro %Φ ⟨#Hpkg, #Hos, #Hlg, #Hlgok, Hmf, Hdsz, Hmr⟩ HΦ
  rcases ms with _ | ⟨b, l⟩
  · simp only [closeMapResM, closeMapBack, mapLen]
    wp_apply DB.munmap.wp_proof_none db (W64 ((0 : Nat) : Int)) $$ [Hmf Hdsz] as ⟨Hmf, Hdsz⟩
    · iframe
    iapply HΦ
    iframe
  · simp only [closeMapResM, closeMapBack, mapLen]
    icases Hmr with ⟨%hm, #Hinv, Hosm, %vf, Hc⟩
    wp_apply hMunmap hne db b l lg p C L m vf hdb hm.1 hm.2.1 hm.2.2 $$ [Hmf Hdsz Hosm Hc]
      as ⟨Hmf, Hdsz, Hosm⟩
    · iframe; iframe #
    iapply HΦ
    iframe

/-- **`db.close()` over owned fields, with no error, the file's `OsMeta` back** (as
for `DB.Close`; the file non-nil): under `FsNoErr`, which refutes the callees' error arms. -/
abbrev DB.close.spec_ownedNoErrM : Prop :=
  FsNoErr →
  ∀ (db : Loc) (lg : GoInterface) (dqr : DFrac) (fli : GoInterface) (wa : GoFunc) (s : GoString)
    (ms : MapSt) (p : BFile) (C : CommitSt) (L : List (Nat × Nat)) (m : OsMeta) (f : Loc) (fd : w64)
    (name : GoString) (d : OsFd),
  db ≠ null → f ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
      db.[DB, go!"logger"] ↦□ lg ∗ boltLogger lg ∗ db.[DB, go!"readOnly"] ↦{dqr} false ∗
      db.[DB, go!"opened"] ↦ true ∗ db.[DB, go!"freelist"] ↦ fli ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦ wa ∗ db.[DB, go!"path"] ↦ s ∗
      mapFields db (DFrac.own 1) ms ∗ db.[DB, go!"datasz"] ↦ W64 (mapLen ms : Int) ∗
      closeMapResM p C L m ms ∗
      db.[DB, go!"file"] ↦ f ∗ fileOwn f fd name (DFrac.own 1) ∗
        osFd fd (DFrac.own 1) d ∗ lockToks fd d }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"close")) (Val #()))
  {{ RET #(interface.nil : GoInterface); db.[DB, go!"readOnly"] ↦{dqr} false ∗
      db.[DB, go!"opened"] ↦ false ∗ db.[DB, go!"freelist"] ↦ interface.nil ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦ func.nil ∗ db.[DB, go!"path"] ↦ (go!"" : GoString) ∗
      mapFields db (DFrac.own 1) (none : MapSt) ∗ db.[DB, go!"datasz"] ↦ W64 0 ∗
      db.[DB, go!"file"] ↦ null ∗ closeMapBack p C L m ms }}

theorem DB.close.wp_proof_ownedNoErrM [os.Assumptions] [syscall.Assumptions]
    (hMunmap : DB.munmap.specNoErr (GF := GF) (hG := hG))
    (hFd : os.File.Fd.spec (GF := GF) (hG := hG))
    (hFlock : syscall.Flock.spec (GF := GF) (hG := hG))
    (hClose : os.File.Close.spec (GF := GF) (hG := hG)) :
    DB.close.spec_ownedNoErrM (GF := GF) (hG := hG) := by
  intro hne db lg dqr fli wa s ms p C L m f fd name d hdb hf
  wp_start as ⟨#Hos, #Hlg, #Hlgok, Hro, Hop, Hfl, Hwa, Hpath, Hmf, Hdsz, Hmr, Hfile, Hfo, Hfd, Hlt⟩
  wp_auto
  -- `munmap`: `nil`, nothing appended, the `OsMeta` back
  wp_apply DB.munmap.wp_closeResNoErrM hMunmap hne db lg ms p C L m hdb $$ [Hmf Hdsz Hmr]
    as ⟨Hmf, Hdsz, Hback⟩
  · iframe; iframe #
  try wp_auto
  rw [decide_eq_false hf]
  iunfold lockToks at Hlt
  icases Hlt with ⟨Hlo, Hfl⟩
  try wp_auto
  wp_func_call
  try wp_auto
  wp_apply hFd f fd name (DFrac.own 1) $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  wp_apply hFlock fd (W64 8) d none false rfl (fun h => absurd rfl h)
    $$ [Hfd Hfl] as %e ⟨%he, Hout⟩
  · iframe; iframe #
  have he0 : e = 0 := by
    rcases he with he | ⟨hn, -⟩ | hn
    · exact he
    · exact absurd rfl hn
    · exact absurd (FsNoErr.on hne) hn
  subst he0
  unfold lockOut
  icases Hout with ⟨%d', Hfd, Hfl, %hd'⟩
  ihave Hlo : lockTok LockKind.ofd fd d' $$ [Hlo]
  · rcases hd'.1 with rfl | rfl
    · iexact Hlo
    · iapply (lockTok_setLk_ne fd d none (by decide)).2; iexact Hlo
  simp only [errnoErr, ↓reduceIte]
  try wp_auto
  wp_apply hClose f fd name d' $$ [Hfo Hfd Hlo Hfl] as %cerr ⟨Hfo, %hc, -⟩
  · unfold lockToks; iframe; iframe #
  obtain rfl : cerr = interface.nil := hc.resolve_right (fun h => h hne)
  try wp_auto
  iapply HΦ
  iframe

end closeM

end bbolt
end EtcdGrove
end Perennial
