/-
**grpc's combined stats handler keeps `grpcStatsHandlerOk`** (#81 D2 §1, 2026-12-04): with two or more
stats handlers, the server's `statsHandler` is `istats.NewCombinedHandler(hs...)`, a
`*combinedHandler` holding them (`srvStatsIs`), whose four methods call each handler's in turn
(the model's `models/grpc/internal/stats/stats.go`, as grpc-go v1.84's `internal/stats/stats.go`):
`TagConn`/`TagRPC` thread the context through the handlers, `HandleConn`/`HandleRPC` call each with
the same context and event. Proved over the translated bodies, not trusted: a `*combinedHandler` over
handlers with `grpcStatsHandlerOk` has it (`grpcStatsHandlerOk_combined`), so the server's stats
handler is `nil` or has it (`srvStatsIs_ok`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer
public import Proof.google_golang_org.grpc.mem.SliceLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.internal.stats.Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem statsCtxFrom_refl (ci : GoInterfaceOk) : ⊢ statsCtxFrom (GF := GF) ci ci := by
  iunfold statsCtxFrom
  imodintro
  iintro %k %R %_ H
  iexact H

theorem statsCtxFrom_trans (a b c : GoInterfaceOk) :
    statsCtxFrom (GF := GF) a b ∗ statsCtxFrom b c ⊢ statsCtxFrom a c := by
  iintro ⟨#Hab, #Hbc⟩
  iunfold statsCtxFrom at Hab
  iunfold statsCtxFrom at Hbc
  iunfold statsCtxFrom
  imodintro
  iintro %k %R %hk H
  iapply Hbc $$ %k %R %hk
  iapply Hab $$ %k %R %hk H

/-- The `*combinedHandler` at `l`, as an interface value. -/
abbrev combinedHandlerVal (l : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty, #l⟩

/-- **The handlers a `*combinedHandler` calls** (persistent): `l` read-only, holding the slice `sl`
read-only at `hs`, each with `grpcStatsHandlerOk`. -/
def combinedOk (l : Loc) (sl : GoSlice) (hs : List GoInterface) : IProp GF :=
  iprop(l ↦□ google_golang_org.grpc.internal.stats.combinedHandler.mk sl ∗ sl ↦*□ hs ∗
    [∗list] h ∈ hs, grpcStatsHandlerOk h)

instance combinedOk_persistent (l : Loc) (sl : GoSlice) (hs : List GoInterface) :
    Persistent (combinedOk (GF := GF) l sl hs) := by
  unfold combinedOk; infer_instance

/-- **`ch.TagRPC(ctx, info)`**: the context threaded through every handler's `TagRPC`. -/
theorem combined_wp_TagRPC (l : Loc) (sl : GoSlice) (hs : List GoInterface) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (info : Loc) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats ∗ combinedOk l sl hs ∗
      context.isContext ci cd ∗ statsCtxOk ci ∗ rpcTagInfoIs info ∗
      ▷ (∀ (ci' : GoInterfaceOk) (vs : GMap GoInterface GoInterface),
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOk ci' ∗ statsCtxFrom ci ci' -∗
          Φ #(GoInterface.ok ci')) ⊢
    WP (App (App (Val #(methods
        (go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty) go!"TagRPC" #l))
      (Val #(GoInterface.ok ci))) (Val #info)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hc, #Hctx, #Hok, #Hinfo, HΦ⟩
  iunfold combinedOk at Hc
  icases Hc with ⟨#Hl, #Hsl, #Hhs⟩
  wp_method_call
  wp_call
  wp_auto
  iStructNamed Hl
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ sl hs DFrac.discard _
    (fun _ => iprop(∃ (hv : GoInterface) (cj : GoInterfaceOk) (vs : GMap GoInterface GoInterface),
      h_ptr ↦ hv ∗ ctx_ptr ↦ GoInterface.ok cj ∗ info_ptr ↦ info ∗
      context.isContext cj { cd with Values := vs } ∗ statsCtxOk cj ∗ statsCtxFrom ci cj)))
    $$ Hsl [h ctx info]
  · iexists _, ci, cd.Values
    iframe
    isplitr
    · iexact Hctx
    isplitr
    · iexact Hok
    iapply statsCtxFrom_refl
  · imodintro
    iintro %i %x %hx ⟨%hv, %cj, %vs, h, ctx, info, #Hcj, #Hokj, #Hfr⟩ Hs
    ihave #Hx := (BigSepL.bigSepL_lookup hx) $$ Hhs
    iunfold grpcStatsHandlerOk at Hx
    icases Hx with ⟨%hi, %Hxe, #Hm⟩
    subst Hxe
    icases Hm with ⟨-, #Htag, -, -⟩
    wp_auto
    wp_apply Htag $$ %cj %{ cd with Values := vs } %info [Hcj Hokj Hinfo]
      as %ck %vs' ⟨#Hck, #Hokk, #Hfr'⟩
    · iframe #
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe Hs
    iexists _, ck, vs'
    iframe
    isplitr
    · iexact Hck
    isplitr
    · iexact Hokk
    iapply statsCtxFrom_trans $$ [Hfr Hfr']
    iframe #
  · iintro ⟨%hv, %cj, %vs, h, ctx, info, #Hcj, #Hokj, #Hfr⟩ Hs
    wp_auto
    iapply HΦ
    iframe #

/-- **`ch.TagConn(ctx, info)`**: the context threaded through every handler's `TagConn`. -/
theorem combined_wp_TagConn (l : Loc) (sl : GoSlice) (hs : List GoInterface) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (info : Loc) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats ∗ combinedOk l sl hs ∗
      context.isContext ci cd ∗ statsCtxOk ci ∗ connTagInfoIs info ∗
      ▷ (∀ (ci' : GoInterfaceOk) (vs : GMap GoInterface GoInterface),
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOk ci' ∗ statsCtxFrom ci ci' -∗
          Φ #(GoInterface.ok ci')) ⊢
    WP (App (App (Val #(methods
        (go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty) go!"TagConn" #l))
      (Val #(GoInterface.ok ci))) (Val #info)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hc, #Hctx, #Hok, #Hinfo, HΦ⟩
  iunfold combinedOk at Hc
  icases Hc with ⟨#Hl, #Hsl, #Hhs⟩
  wp_method_call
  wp_call
  wp_auto
  iStructNamed Hl
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ sl hs DFrac.discard _
    (fun _ => iprop(∃ (hv : GoInterface) (cj : GoInterfaceOk) (vs : GMap GoInterface GoInterface),
      h_ptr ↦ hv ∗ ctx_ptr ↦ GoInterface.ok cj ∗ info_ptr ↦ info ∗
      context.isContext cj { cd with Values := vs } ∗ statsCtxOk cj ∗ statsCtxFrom ci cj)))
    $$ Hsl [h ctx info]
  · iexists _, ci, cd.Values
    iframe
    isplitr
    · iexact Hctx
    isplitr
    · iexact Hok
    iapply statsCtxFrom_refl
  · imodintro
    iintro %i %x %hx ⟨%hv, %cj, %vs, h, ctx, info, #Hcj, #Hokj, #Hfr⟩ Hs
    ihave #Hx := (BigSepL.bigSepL_lookup hx) $$ Hhs
    iunfold grpcStatsHandlerOk at Hx
    icases Hx with ⟨%hi, %Hxe, #Hm⟩
    subst Hxe
    icases Hm with ⟨#Htag, -, -, -⟩
    wp_auto
    wp_apply Htag $$ %cj %{ cd with Values := vs } %info [Hcj Hokj Hinfo]
      as %ck %vs' ⟨#Hck, #Hokk, #Hfr'⟩
    · iframe #
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe Hs
    iexists _, ck, vs'
    iframe
    isplitr
    · iexact Hck
    isplitr
    · iexact Hokk
    iapply statsCtxFrom_trans $$ [Hfr Hfr']
    iframe #
  · iintro ⟨%hv, %cj, %vs, h, ctx, info, #Hcj, #Hokj, #Hfr⟩ Hs
    wp_auto
    iapply HΦ
    iframe #

/-- **`ch.HandleConn(ctx, ev)`**: every handler's `HandleConn`, at the same context and event (`ConnBegin`, `ConnEnd`). -/
theorem combined_wp_HandleConn (l : Loc) (sl : GoSlice) (hs : List GoInterface) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ev : GoInterface) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats ∗ combinedOk l sl hs ∗
      context.isContext ci cd ∗ statsCtxOk ci ∗ connEvIs ev ∗ ▷ (True -∗ Φ #()) ⊢
    WP (App (App (Val #(methods
        (go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty) go!"HandleConn" #l))
      (Val #(GoInterface.ok ci))) (Val #ev)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hc, #Hctx, #Hok, #Hev, HΦ⟩
  iunfold combinedOk at Hc
  icases Hc with ⟨#Hl, #Hsl, #Hhs⟩
  wp_method_call
  wp_call
  wp_auto
  iStructNamed Hl
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ sl hs DFrac.discard _
    (fun _ => iprop(∃ hv : GoInterface,
      h_ptr ↦ hv ∗ ctx_ptr ↦ GoInterface.ok ci ∗ stats_ptr ↦ ev)))
    $$ Hsl [h ctx stats]
  · iexists _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%hv, h, ctx, stats⟩ Hs
    ihave #Hx := (BigSepL.bigSepL_lookup hx) $$ Hhs
    iunfold grpcStatsHandlerOk at Hx
    icases Hx with ⟨%hi, %Hxe, #Hm⟩
    subst Hxe
    icases Hm with ⟨-, -, #Hh, -⟩
    wp_auto
    wp_apply Hh $$ %ci %cd %ev []
    · iframe #
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe Hs
    iexists _
    iframe
  · iintro ⟨%hv, h, ctx, stats⟩ Hs
    wp_auto
    iapply HΦ
    itrivial

/-- **`ch.HandleRPC(ctx, ev)`**: every handler's `HandleRPC`, at the same context and event (the server's RPC events). -/
theorem combined_wp_HandleRPC (l : Loc) (sl : GoSlice) (hs : List GoInterface) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ev : GoInterface) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats ∗ combinedOk l sl hs ∗
      context.isContext ci cd ∗ statsCtxOk ci ∗ rpcEvIs ev ∗ ▷ (True -∗ Φ #()) ⊢
    WP (App (App (Val #(methods
        (go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty) go!"HandleRPC" #l))
      (Val #(GoInterface.ok ci))) (Val #ev)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hc, #Hctx, #Hok, #Hev, HΦ⟩
  iunfold combinedOk at Hc
  icases Hc with ⟨#Hl, #Hsl, #Hhs⟩
  wp_method_call
  wp_call
  wp_auto
  iStructNamed Hl
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ sl hs DFrac.discard _
    (fun _ => iprop(∃ hv : GoInterface,
      h_ptr ↦ hv ∗ ctx_ptr ↦ GoInterface.ok ci ∗ stats_ptr ↦ ev)))
    $$ Hsl [h ctx stats]
  · iexists _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%hv, h, ctx, stats⟩ Hs
    ihave #Hx := (BigSepL.bigSepL_lookup hx) $$ Hhs
    iunfold grpcStatsHandlerOk at Hx
    icases Hx with ⟨%hi, %Hxe, #Hm⟩
    subst Hxe
    icases Hm with ⟨-, -, -, #Hh⟩
    wp_auto
    wp_apply Hh $$ %ci %cd %ev []
    · iframe #
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe Hs
    iexists _
    iframe
  · iintro ⟨%hv, h, ctx, stats⟩ Hs
    wp_auto
    iapply HΦ
    itrivial

/-- **A `*combinedHandler` over handlers with `grpcStatsHandlerOk` has it** (proved over the
translated methods: `combined_wp_*`). -/
theorem grpcStatsHandlerOk_combined (l : Loc) (sl : GoSlice) (hs : List GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats ∗ combinedOk l sl hs ⊢
    grpcStatsHandlerOk (interface.mkOk
      (go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty) #l) := by
  iintro ⟨#Hpkg, #Hc⟩
  iunfold grpcStatsHandlerOk
  iexists ⟨go.GoType.PointerType google_golang_org.grpc.internal.stats.combinedHandler.ty, #l⟩
  isplitr
  · ipureintro; rfl
  imodintro
  isplitr
  · iintro %ci %cd %info !> %Φ ⟨#H1, #H2, #H3⟩ HΦ
    iapply (combined_wp_TagConn l sl hs ci cd info Φ)
    iframe #
    iexact HΦ
  isplitr
  · iintro %ci %cd %info !> %Φ ⟨#H1, #H2, #H3⟩ HΦ
    iapply (combined_wp_TagRPC l sl hs ci cd info Φ)
    iframe #
    iexact HΦ
  isplitr
  · iintro %ci %cd %ev !> %Φ ⟨#H1, #H2, #H3⟩ HΦ
    iapply (combined_wp_HandleConn l sl hs ci cd ev Φ)
    iframe #
    iexact HΦ
  · iintro %ci %cd %ev !> %Φ ⟨#H1, #H2, #H3⟩ HΦ
    iapply (combined_wp_HandleRPC l sl hs ci cd ev Φ)
    iframe #
    iexact HΦ

/-- **The server's stats handler is `nil` or has `grpcStatsHandlerOk`** (`srvStatsIs`: none, one
handler, or a `*combinedHandler` over two or more, each with it). -/
theorem srvStatsIs_ok (v : GoInterface) (sl : GoSlice) (hs : List GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats ∗ srvStatsIs v sl hs ⊢
    ⌜v = GoInterface.nil⌝ ∨ grpcStatsHandlerOk v := by
  iintro ⟨#Hpkg, H⟩
  iunfold srvStatsIs at H
  icases H with ⟨#Hsl, #Hhs, (⟨%Hn, %Hv⟩ | ⟨%h, %Hh⟩ | ⟨%l, %Hl, #Hl⟩)⟩
  · ileft; ipureintro; exact Hv
  · obtain ⟨rfl, rfl⟩ := Hh
    iright
    iapply BigSepL.bigSepL_singleton.1 $$ Hhs
  · obtain ⟨-, rfl⟩ := Hl
    iright
    iapply grpcStatsHandlerOk_combined
    iframe #
    iunfold combinedOk
    iframe #

end proof

end EtcdGrove
end Perennial
