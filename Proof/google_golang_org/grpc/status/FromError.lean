/-
`status.FromError` of an error grpc accepts, and the `Code()` and `Message()` of the `*Status` it
returns: proved over grpc's translated `status` and `internal/status` (status-bodies, 2026-11-25; until
then a trust-boundary axiom). See `Spec/google_golang_org/grpc/status/FromError.lean`.
-/
module

public import Spec.google_golang_org.grpc.status.FromError
public import Spec.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError__Error
public import Proof.google_golang_org.grpc.internal.status.Methods

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [status_sem : google_golang_org.grpc.status.Assumptions]

/-- `status.FromError` (`status/status.go:96-127`): `nil` gives `(nil, true)`; an error whose type
has `GRPCStatus() *Status` (a `*status.Error`, `grpcStatusIs`) the status it holds and `true`; any
other (a leaf, so `errors.As` finds nothing) `New(Unknown, err.Error())` and `false`. -/
theorem status.FromError.wp_proofTriple [HasExt reflectExt] (err : GoInterface) (m : GoString) (c : w32)
    (hE : ∀ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
      err = interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x →
      ⊢ (□ ∀ Ψ : val → IProp GF, ▷ Ψ #x.desc' -∗
        WP (App (Val #(methods go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty go!"Error" #x))
          (Val #())) {{ Ψ }} : IProp GF)) :
    status.FromError.triple (GF := GF) err m c := by
  wp_start as ⟨#Hok, #Hd, #Hc⟩
  cases err with
  | nil =>
    wp_auto
    ihave %hc := statusCodeIs_nil_eq c $$ Hc
    ihave %hm := descIs_nil_eq m $$ Hd
    subst hc hm
    iapply HΦ
    isplitr
    · ipureintro; intro; rfl
    isplitr
    · iintro !> %Ψ HΨ
      wp_apply Status.Code.wp_proofNil
      iapply HΨ
    isplitr
    · iintro !> %Ψ HΨ
      wp_apply Status.Message.wp_proofNil
      iapply HΨ
    isplitr
    · iintro !> %e' %h
      exact absurd h.2 nofun
    isplitr
    · ipureintro; intro e' h; cases h
    · ipureintro; rintro ⟨e', h, -⟩; cases h
  | ok e =>
    by_cases hg : methodSet e.ty !! go!"GRPCStatus" = some grpcStatusSig
    · ihave ⟨%s', %m', #Hgc⟩ := statusCodeIs_GRPC e c hg $$ Hc
      ihave %hty := grpcStatusIs_ty _ _ _ _ $$ Hgc
      ihave ⟨%s, %c', #Hgd⟩ := descIs_GRPC e m hg hty $$ Hd
      ihave %hag := status.grpcStatusIs_agree _ _ _ _ _ _ _ $$ Hgd Hgc
      obtain ⟨rfl, rfl, rfl⟩ := hag
      ihave #Hw := status.grpcStatusIs_wp _ _ _ _ $$ Hgd
      ihave #Hro := status.grpcStatusIs_statusAt _ _ _ _ $$ Hgd
      ihave %hsn := status.statusAt_nonnull _ _ _ $$ Hro
      wp_auto
      rw [typeSetContains_grpcstatus, decide_eq_true hg]
      simp only [↓reduceIte]
      wp_auto
      wp_apply Hw
      rw [decide_eq_false hsn]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; intro; rfl
      isplitr
      · iintro !> %Ψ HΨ
        wp_apply (Status.Code.wp_proofRo s c' m) $$ [Hro]
        · iexact Hro
        iapply HΨ
      isplitr
      · iintro !> %Ψ HΨ
        wp_apply (Status.Message.wp_proofRo s c' m) $$ [Hro]
        · iexact Hro
        iapply HΨ
      isplitr
      · iintro !> %e' %h
        exact absurd h.1 nofun
      isplitr
      · ipureintro; intro e' h hne; cases h; exact absurd hg hne
      · ipureintro; intro; rfl
    · have hts : go.typeSetContains e.ty google_golang_org.grpc.status.grpcstatus.ty = false := by
        rw [typeSetContains_grpcstatus]; simpa using hg
      ihave %hc := statusCodeIs_noGRPC_eq e c hg $$ Hc
      subst hc
      ihave #HE : (□ ∀ Ψ : val → IProp GF, ▷ Ψ #m -∗
          WP (App (Val #(methods e.ty go!"Error" e.v)) (Val #())) {{ Ψ }}) $$ []
      · ihave #Hdn := descIs_noGRPC e m hg $$ Hd
        icases Hdn with (%hx | #Hm)
        · obtain ⟨x, hx, rfl⟩ := hx
          have hE' := hE x hx
          simp only [interface.mkOk] at hx
          injection hx with hx
          subst hx
          iapply hE'
        · unfold errorMsgIs
          iexact Hm
      ihave %hleaf : ⌜_root_.Perennial.errors.isLeafError e⌝ $$ [Hok]
      · unfold statusErrOk
        icases Hok $$ %e %rfl with ⟨-, %hl, -⟩
        ipureintro; exact hl
      -- (reflect-ext) the model's reflection on `e`'s type is defined, and the type has a Lean
      -- representation (`statusErrOk`'s `errReflOk`): what `errors.As`'s no-match needs
      ihave %hrefl : ⌜errReflOk (GF := GF) e⌝ $$ [Hok]
      · unfold statusErrOk
        icases Hok $$ %e %rfl with ⟨-, -, -, -, -, %hr⟩
        ipureintro; exact hr
      wp_auto
      rw [hts]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
      · iPkgInit
      have hT : _root_.Perennial.errors.AsTarget google_golang_org.grpc.status.grpcstatus.ty := by
        left; rw [go.is_underlying (t := google_golang_org.grpc.status.grpcstatus.ty)]; exact ⟨_, rfl⟩
      wp_apply (_root_.Perennial.errors.wp_As.2.2 0 (GoInterface.ok e) gs_ptr GoInterface.nil hT)
        $$ [gs] as gs
      · iframe gs
        simp only [_root_.Perennial.errors.asNoMatch]
        ipureintro
        have hm : go.layoutModelled google_golang_org.grpc.status.grpcstatus.ty = false := by
          unfold google_golang_org.grpc.status.grpcstatus.ty; decide
        obtain ⟨hk, hn, -⟩ := _root_.Perennial.errors.asTargetKind_interface grpcstatus_isInterface hm
        refine ⟨Or.inr ⟨e, rfl, hleaf, ?_, hrefl.1, hk, hn, hm, ?_⟩, fun ii h => ?_⟩
        · unfold _root_.Perennial.errors.asAssignable
          rw [grpcstatus_isInterface]; simpa using hts
        · intro h; rw [grpcstatus_isInterface] at h; cases h
        · cases h; exact errReflOk_tyRepr hrefl _
      wp_apply HE
      wp_apply status.New.wp_proofStatusAt as %st #Hst
      iapply HΦ
      isplitr
      · ipureintro; intro h; cases h
      isplitr
      · iintro !> %Ψ HΨ
        wp_apply (Status.Code.wp_proofRo st (W32 2) m) $$ [Hst]
        · iexact Hst
        iapply HΨ
      isplitr
      · iintro !> %Ψ HΨ
        wp_apply (Status.Message.wp_proofRo st (W32 2) m) $$ [Hst]
        · iexact Hst
        iapply HΨ
      isplitr
      · iintro !> %e' %h
        obtain ⟨-, he⟩ := h
        cases he
        iexact HE
      isplitr
      · ipureintro; intros; rfl
      · ipureintro; rintro ⟨e', he, hg'⟩; cases he; exact absurd hg' hg

/-- `status.FromError` of every error, given `EtcdError.Error()`'s spec. -/
theorem status.FromError.wp_proof [HasExt reflectExt]
    (wp_EtcdErrorError : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG)) :
    status.FromError.spec (GF := GF) (hG := hG) := by
  intro err m c
  refine status.FromError.wp_proofTriple err m c (fun x _ => ?_)
  iintro !> %Ψ HΨ
  wp_apply wp_EtcdErrorError
  iapply HΨ

/-- `status.FromError` of an error that is no `EtcdError` value. -/
theorem status.FromError.wp_proofNE [HasExt reflectExt] : status.FromError.specNE (GF := GF) (hG := hG) := by
  intro err m c hne
  exact status.FromError.wp_proofTriple err m c (fun x hx => absurd hx (hne x))

end proof

end EtcdGrove
end Perennial
