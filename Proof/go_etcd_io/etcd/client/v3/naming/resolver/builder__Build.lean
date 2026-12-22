/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/resolver/builder__Build.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.builder__Build
public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.resolver__watch
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.NewManager
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__NewWatchChannel
public import Spec.google_golang_org.grpc.status.Errorf
public import Proof.context.LibKeysChain
public import Perennial.Proof.context.Results
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

theorem builder.Build.wp_proof (wp_TrimPrefix : _root_.Perennial.strings.TrimPrefix.spec (GF := GF) (hG := hG))
    (wp_NewManager : NewManager.spec (GF := GF) (hG := hG))
    (wp_NewWatchChannel : endpointManager.NewWatchChannel.spec (GF := GF) (hG := hG))
    (wp_Errorf : status.Errorf.spec_args (GF := GF) (hG := hG))
    (wp_watch : resolver.watch.spec (GF := GF) (hG := hG)) :
    builder.Build.spec (GF := GF) (hG := hG) := by
  intro cl api w t ci o γ dup R hcl ht hsz hszw
  wp_start as ⟨Hlt, #Hcli, #Hwc, #Hce, #HAU, #Hlaw, #Hconn, HR⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hcci := _root_.Perennial.context.isClosedchanInit_of_init $$ Pctx
  wp_auto
  wp_join iprop(endpoint_ptr ↦ (if t.URL'.Path' = [] then t.URL'.Opaque' else t.URL'.Path') ∗ target_ptr ↦ t)
    with [endpoint target] as ⟨endpoint, target⟩
  · rw [ite_eq_left Hif]
    iframe
  · rw [ite_eq_right Hif]
    iframe
  (try wp_auto)
  wp_apply wp_TrimPrefix
  (try wp_auto)
  rw [show _root_.Perennial.strings.trimPrefix (if t.URL'.Path' = [] then t.URL'.Opaque' else t.URL'.Path') go!"/" =
    resTarget t from rfl]
  iStructNamed «$r0»
  wp_apply context.wp_Background
  wp_apply context.wp_WithCancel_Background iprop(True) $$ [$Pctx $Hcci]
    as %cctx %γc %cancel ⟨#Hcancel, #Hcctx, -, #Hfrom⟩
  ihave #HoC := metadata.outgoingCtxOkC_bgFrom cctx $$ Hfrom
  (try wp_auto)
  wp_apply (wp_NewManager cl (resTarget t) hcl ht) as %m #Hem
  (try wp_auto)
  wp_apply (wp_NewWatchChannel m cl api w (resTarget t) γ dup cctx _ _ hsz hszw) $$ [Hlt]
    as %ch %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · iapply ctxOk_of_isContext; iframe #
    isplitl []
    · iunfold ctxErrClientAllW at Hce
      iapply Hce $$ Hcctx
    · iapply EtcdGrove.context.watchCtx_of_isContext; iframe #
  icases Hout with (⟨%he, %γn, %σ₀, #Hp, %Hwf, #Hch, Hrd⟩ | ⟨%he, #Hke⟩)
  · subst he
    (try wp_auto)
    ipersist cancel
    ipersist ctx
    ipersist cc
    ipersist wch
    imod sync.init_WaitGroup (sync.join.wgjN.@"wg") _ $$ wg with ⟨%γwg, Hwg⟩
    imod sync.join.init _ γwg $$ Hwg with Hwg
    wp_apply (sync.join.WaitGroup.wp_Add iprop(∃ c : Nat, R c) _ iprop(True) (W32 0)) $$ [Hwg] as ⟨Hwg, Hdn⟩
    · iframe Hwg; ipureintro; word
    (try wp_auto)
    wp_apply (wp_fork (e := (App (Val («$r0_ptr» @!! go.GoType.PointerType resolver.resolver.ty @!! go!"watch")) (Val #()))))
      $$ [Hrd HR Hdn]
    · wp_apply (wp_watch «$r0_ptr» ch ci cctx _ γ (resTarget t) γn σ₀ R) $$ [Hrd HR Hdn]
      · iframe Hrd HR Hdn
        iframe #
        isplitl
        · iapply EtcdGrove.context.watchCtx_of_isContext; iframe #
        · ipureintro; exact Hwf
      itrivial
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists «$r0_ptr»
    isplitr
    · ipureintro; rfl
    iunfold isResolver
    iexists cancel, γc
    iframe cancel
    isplitl []
    · iunfold context.cancelSpec
      iexact Hcancel
    rw [show W32 0 + W32 1 = W32 1 from rfl]
    iapply sync.join.ownAdder_wand $$ [] Hwg
    iintro ⟨-, H⟩
    iexact H
  obtain ⟨Hne, hnull⟩ := he
  cases err with
  | nil => exact absurd rfl Hne
  | ok e =>
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface) (l := [GoInterface.ok e])
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    (try wp_auto)
    ihave Hargs : ([∗list] x;a ∈ [GoInterface.ok e];[_root_.Perennial.fmt.Arg.method fun _ => True],
        _root_.Perennial.fmt.isArg (GF := GF) x a) $$ []
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl
      · iapply isArg_of_kvErr; iexact Hke
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
    wp_apply (wp_Errorf (W32 13) _
        [.lit go!"resolver: failed to new watch channer: ", .dir none _root_.Perennial.fmt.verb_s] _
        [GoInterface.ok e] [.method fun _ => True] (DFrac.own 1) (by fmt_encode) (by fmt_fits))
      $$ [$Hasl $Hargs] as %e2 ⟨%s2, -, -, -, %He2, -⟩
    · ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    iframe HR
    ipureintro; exact ⟨He2, rfl⟩

end proof

end naming
end EtcdGrove
end Perennial
