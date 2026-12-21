/-
**`HashByRev`'s own errors are `hkvErrOk`** (#99, helper "http", 2026-12-19): an `rpctypes.EtcdError` value (the
`ErrCompacted`, `ErrFutureRev`, `ErrClusterIDMismatch` it returns on a `400`/`412`) and an `errors.New`-like
`*errors.errorString` (`fmt.Errorf`'s, of a format without `%w`) log (`http.errStrOk`) and walk for
`EtcdError` targets (`hkvEtcdIsOk`): each is a leaf, and an `EtcdError` target is comparable with it
(`etcdError_comparable`; a pointer is of another type). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.errors.EtcdErrorCmp
public import Proof.errors.ErrStr
public import Proof.errors.NewVar
public import Spec.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError__Error
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3.v3rpc.rpctypes

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ta : EtcdError.TypeAssumptions]
variable [tc : _root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions]
variable [esem : _root_.Perennial.errors.Assumptions]

/-- A leaf error without an `Is` method, whose value is an `EtcdError` if its type is `EtcdError`'s, walks for
`EtcdError` targets. -/
theorem hkvEtcdIsOk_leaf (ii : GoInterfaceOk) (hleaf : _root_.Perennial.errors.isLeafError ii)
    (hIs : methodSet ii.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]))
    (hty : ii.ty = EtcdError.ty → ∃ v : EtcdError, ii.v = #v) :
    ⊢ hkvEtcdIsOk (GF := GF) (GoInterface.ok ii) := by
  iunfold hkvEtcdIsOk
  iintro !> %x
  iexists (· = GoInterface.ok ii), (fun _ b => b = false), (fun _ cs => cs = [])
  isplitr
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro tii ht
    unfold interface.mkOk at ht
    injection ht with ht
    subst ht
    exact etcdError_comparable _ x (fun ii' hS hty' => by
      injection hS with hS; subst hS; exact hty hty')
  iapply _root_.Perennial.errors.errorWalkTree_leaf ii _ hleaf hIs

/-- **An `EtcdError` value is `hkvErrOk`.** -/
theorem etcdError_hkvErrOk (hE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG))
    (hty : go_etcd_io.etcd.cache.v3.rpctypesEtcdErrorTy (GF := GF) (hG := hG)) (x : EtcdError) :
    ⊢ hkvErrOk (GF := GF) (interface.mkOk EtcdError.ty #x) := by
  obtain ⟨hleaf, -, hIs, hF, hEr⟩ := hty
  have hIs' : methodSet EtcdError.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) := by
    rw [hIs]; simp
  iunfold hkvErrOk
  isplitr
  · unfold http.errStrOk
    iright
    iexists ⟨EtcdError.ty, #x⟩
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %Φ HΦ
      wp_apply hE x
      iapply HΦ
    isplitl
    rotate_left
    · ipureintro; exact ⟨hF, hEr⟩
    unfold http.errTreeOk
    iintro !> %target %Ht
    iexists (· = interface.mkOk EtcdError.ty #x), (fun _ => False)
    isplitr
    · ipureintro
      refine ⟨rfl, ?_⟩
      intro ii tii hS htg htyEq
      obtain ⟨T, l, hT, -⟩ := Ht tii htg
      unfold interface.mkOk at hS
      injection hS with hS
      subst hS
      exfalso
      rw [← htyEq] at hT
      revert hT; unfold EtcdError.ty; simp
    iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ (hleaf _) hIs'
  · iapply hkvEtcdIsOk_leaf ⟨EtcdError.ty, #x⟩ (hleaf _) hIs' (fun _ => ⟨x, rfl⟩)

/-- **An `*errors.errorString` whose `Error()` returns its message is `hkvErrOk`** (`fmt.Errorf`'s error of a format
without `%w`). -/
theorem errorString_hkvErrOk (x : Loc) (msg : GoString) :
    ⊢ (□ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
          go!"Error" #x)) (Val #())) {{ Φ }}) -∗
      hkvErrOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #HM
  iunfold hkvErrOk
  isplitr
  · iapply http.errorString_errStrOk x msg $$ HM
  have hl := errorString_leaf x
  iapply hkvEtcdIsOk_leaf _ hl.2.1 hl.2.2 (fun h => by
    exfalso; revert h; unfold EtcdError.ty; simp)

/-- **The three `rpctypes` errors `HashByRev` returns are `hkvErrOk`** (`ErrCompacted`, `ErrFutureRev`,
`ErrClusterIDMismatch`: `EtcdError` values, `rpctypesInit`). -/
theorem rpctypes_hkvErrs [_root_.Perennial.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (hE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      (∃ e : GoInterface, globalAddr ErrCompacted ↦□ e ∗ ⌜e ≠ GoInterface.nil⌝ ∗ hkvErrOk e) ∗
      (∃ e : GoInterface, globalAddr ErrFutureRev ↦□ e ∗ ⌜e ≠ GoInterface.nil⌝ ∗ hkvErrOk e) ∗
      (∃ e : GoInterface, globalAddr ErrClusterIDMismatch ↦□ e ∗ ⌜e ≠ GoInterface.nil⌝ ∗ hkvErrOk e) := by
  iintro #Hp
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hri with ⟨⟨%eF, #HF, -, -, %TF⟩, ⟨%eC, #HC, -, -, -, %TC⟩, -, -, %Hty, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%xM, #HM⟩, -⟩
  obtain ⟨xF, hxF⟩ := TF
  obtain ⟨xC, hxC⟩ := TC
  isplitr
  · iexists GoInterface.ok eC
    iframe HC
    isplitr
    · ipureintro; exact nofun
    rw [hxC]
    iapply etcdError_hkvErrOk hE Hty xC
  isplitr
  · iexists GoInterface.ok eF
    iframe HF
    isplitr
    · ipureintro; exact nofun
    rw [hxF]
    iapply etcdError_hkvErrOk hE Hty xF
  · iexists _
    iframe HM
    isplitr
    · ipureintro; exact nofun
    iapply etcdError_hkvErrOk hE Hty xM

end lemmas

end EtcdGrove
end Perennial
