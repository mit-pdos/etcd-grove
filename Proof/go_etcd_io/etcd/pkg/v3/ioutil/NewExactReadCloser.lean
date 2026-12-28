/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/ioutil/NewExactReadCloser.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.NewExactReadCloser
public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.exactReadCloser__Read
public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.exactReadCloser__Close

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

theorem ioutil.NewExactReadCloser.wp_proof
    (hRead : ioutil.exactReadCloser.Read.spec (GF := GF) (hG := hG))
    (hClose : ioutil.exactReadCloser.Close.spec (GF := GF) (hG := hG)) :
    ioutil.NewExactReadCloser.spec (GF := GF) (hG := hG) := by
  intro rc total size image hsz
  wp_start as ⟨Hr, #Hcl⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #HEOF := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at HEOF
  icases HEOF with ⟨%x, #He, -, -⟩
  iunfold io.exactReader at Hr
  icases Hr with ⟨%ri, %S, %hri, #Hstream, #Hbound, HS⟩
  subst hri
  wp_auto
  wp_alloc l as Hl
  iStructNamed Hl
  ipersist «rc»
  ipersist totalBytes
  iapply wp_fupd
  wp_auto
  imod ghostVar_alloc (W64 0) with ⟨%γ, Hg⟩
  icases (ghostVar_split_half γ 1 (W64 0)).1 $$ Hg with ⟨Hg, Hg'⟩
  imod inv_alloc ioutil.exactN ⊤ iprop(∃ v : w64,
      sync.atomic.ownInt64 (structFieldRef ioutil.exactReadCloser go!"br" l) (DFrac.own 1) v ∗
      ghostVar γ (1 : Qp).half v) $$ [br Hg'] with #Hinv
  · inext; iexists (W64 0); iframe Hg'
    rw [sync.atomic.ownInt64_unseal]; unfold sync.atomic.ownInt64Def
    iExactEq br; rfl
  ihave #Hl : ioutil.isExact l ri total γ $$ []
  · unfold ioutil.isExact; iframe «rc» totalBytes Hinv
  imodintro
  iapply HΦ
  isplitl
  · unfold io.streams
    iexists _, (fun r => iprop(ioutil.exactCount γ r ∗ S r)), _
    iframe He
    isplitr
    · ipureintro; exact ⟨rfl, by
        first
          | (simp [_root_.Perennial.io.multiReader.ty, ioutil.exactReadCloser.ty]; done)
          | (unfold _root_.Perennial.io.multiReader.ty ioutil.exactReadCloser.ty; decide)⟩
    isplitr
    · unfold _root_.Perennial.io.readerOkOut
      iintro !> %r %p %xs %Ψ !> ⟨⟨Hg, HS⟩, Hp⟩ HΨ
      dsimp only
      wp_apply hRead l ri total γ size image S _ r p xs hsz
        $$ [$Hpkg $Hl $Hstream $Hbound $He $Hg $HS $Hp] as %n %err ⟨%ys, %hy, #Herr, Hp, Hg, HS⟩
      obtain ⟨hn, hle, himg⟩ := hy
      iunfold io.errAt at Herr
      icases Herr with ⟨#Herr, %hty⟩
      iapply HΨ
      iexists ys, _
      iframe Hp Hg HS
      isplitr
      · ipureintro
        refine ⟨hn, hle, List.prefix_append _ _, ?_⟩
        rw [List.length_append, List.length_drop]; omega
      isplitr
      · unfold _root_.Perennial.io.errAt
        icases Herr with (%hnil | #Herr)
        · ileft; ipureintro; exact hnil
        iright; imodintro
        by_cases h : err = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x
        · ileft; ipureintro; exact ⟨h, himg h⟩
        · iright; iframe Herr; ipureintro; exact h
      · ipureintro; exact hty
    · dsimp only; unfold ioutil.exactCount; iframe HS; iexact Hg
  · iintro !> %Ψ !> - HΨ
    wp_apply hClose l ri total γ $$ [$Hpkg $Hl $Hcl] as %err Herr
    iapply HΨ; iexact Herr

end proof

end EtcdGrove
end Perennial
