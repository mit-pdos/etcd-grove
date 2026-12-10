/- Lean-first (no Rocq counterpart).
# `Create`'s two open calls, with the witness up to the open laws (#85 A6.1, `CreateOpen.lean`)

`wp_removeAllTmpOpen` (`wp_removeAllTmp` of `CreateTmp.lean`) and `wp_cdaOpen` (`fileutil.CreateDirAll.spec`):
each call's error witnesses the file system failing, or the call's open law failing (by cases on the law:
when it holds, its triple gives the witness; otherwise the callee's spec, and the law's negation).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateTmp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

section rm
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os_sem : os.Assumptions]

/-- `wp_removeAllTmp` with the failure witness up to `wal.Create.rmTmpLaw`. -/
theorem wp_removeAllTmpOpen (wp_RmSub : os.RemoveAll.specSubS (GF := GF) (hG := hG))
    (d b : GoString) (R : Roots) (j : Ino) (qd : Qp) (h : NamesH) (hb : NameOk b) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ tmpAny j b h ∗
        osCallPerm (callKey R d) 1 }}
      (App (Val (@! os.RemoveAll)) (Val #(child d b)))
    {{ (err : GoInterface), RET #err; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
        (∃ h', tmpAny j b h' ∗
          ⌜err = interface.nil → FsNoErrAt (child d b) → FsNoErrAt d → h'.cur !! b = none⌝) ∗
        fmtErrorOkOrNil err ∗
        ⌜err ≠ interface.nil → ¬ FsNoErr ∨ ¬ PathFits (child d b) ∨
          ¬ wal.Create.rmTmpLaw (GF := GF) (hG := hG)⌝ }} := by
  by_cases hL : wal.Create.rmTmpLaw (GF := GF) (hG := hG)
  · iintro %Φ ⟨#Hpkg, #Hinv, #Hsi, Hp, Ht, Hperm⟩ HΦ
    unfold tmpAny tmpCls
    icases Ht with ⟨Hn, %ct, Hct, %hct⟩
    wp_apply hL d b j R qd h ct hb hct.1 hct.2 $$ [Hp Hn Hct Hperm]
      as %err ⟨Hp, Hperm, ⟨%h', %cl', Hn, Hcl, %hpost⟩, Hok, %hw⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    obtain ⟨hes, hcs, hnil⟩ := hpost
    iapply HΦ
    iframe Hp Hperm Hok
    isplitl [Hn Hcl]
    · iexists h'
      isplitl [Hn Hcl]
      · iframe Hn
        iexists cl'
        iframe Hcl
        ipureintro
        exact ⟨SubCover.of_sub hct.1 hcs (fun n hn => hes b n hn), ClRanked.of_sub hcs hct.2⟩
      · ipureintro; exact hnil
    · ipureintro
      intro hne
      rcases hw hne with h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
  · iintro %Φ Hpre HΦ
    wp_apply wp_removeAllTmp wp_RmSub d b R j qd h hb $$ [Hpre] as %err ⟨Hp, Hperm, Ht, Hok⟩
    · iexact Hpre
    iapply HΦ
    iframe Hp Hperm Ht Hok
    ipureintro
    exact fun _ => .inr (.inr hL)

end rm

section cda
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- `fileutil.CreateDirAll.spec` with the failure witness up to `wal.Create.cdaLaw`. -/
theorem wp_cdaOpen (wp_CDA : fileutil.CreateDirAll.spec (GF := GF) (hG := hG))
    (lg : Loc) (R : Roots) (jp : Ino) (d parent name : GoString) (qp : Qp) (h : NamesH)
    (hd : d = child parent name) (hn : NameOk name) (hl : d.length < 2 ^ 60) (hh : h.cur !! name = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R parent (DFrac.own qp) jp ∗
        osCallPerm (callKey R parent) 1 ∗ osNames jp (.only [name]) (DFrac.own 1) h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg)) (Val #d))
    {{ (err : GoInterface), RET #err; osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
        ((⌜err ≠ interface.nil ∧ (¬ FsNoErr ∨ ¬ PathFits (child d go!".touch") ∨
            ¬ wal.Create.cdaLaw (GF := GF) (hG := hG))⌝ ∗ ∃ h', tmpDirH jp name h') ∨
          (⌜err = interface.nil⌝ ∗ ∃ (h' hJ : NamesH) (J : Ino) (n : Nat),
            ⌜h'.cur !! name = some (.dir J) ∧ h'.next ≤ n ∧ hJ.cur = ∅⌝ ∗
            osNames jp (.only [name]) (DFrac.own 1) h' ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
            osCommitLb n)) }} := by
  by_cases hL : wal.Create.cdaLaw (GF := GF) (hG := hG)
  · iintro %Φ Hpre HΦ
    wp_apply hL lg R jp d parent name qp h hd hn hl hh $$ [Hpre] as %err ⟨Hp, Hperm, Hr⟩
    · iexact Hpre
    iapply HΦ
    iframe Hp Hperm
    icases Hr with (⟨%he, Ht⟩ | Hs)
    · ileft; iframe Ht; ipureintro
      exact ⟨he.1, he.2.elim .inl (fun h1 => .inr (.inl h1))⟩
    · iright; iexact Hs
  · iintro %Φ Hpre HΦ
    wp_apply wp_CDA lg R jp d parent name qp h hd hn hl hh $$ [Hpre] as %err ⟨Hp, Hperm, Hr⟩
    · iexact Hpre
    iapply HΦ
    iframe Hp Hperm
    icases Hr with (⟨%he, Ht⟩ | Hs)
    · ileft; iframe Ht; ipureintro
      exact ⟨he, .inr (.inr hL)⟩
    · iright; iexact Hs

end cda

end EtcdGrove
end Perennial
