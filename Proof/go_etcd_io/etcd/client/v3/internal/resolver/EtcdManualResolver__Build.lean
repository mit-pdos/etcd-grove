/-
Proof of `Spec/go_etcd_io/etcd/client/v3/internal/resolver/EtcdManualResolver__Build.lean`, over the
translated code (#81 group D, 2026-12-03; until then inside the trust-boundary axiom
`etcdResolver_grpc`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver__Build
public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver__state

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.resolver.Assumptions]
variable [manual_sem : google_golang_org.grpc.resolver.manual.Assumptions]

open go_etcd_io.etcd.client.v3.internal.resolver (EtcdManualResolver)
open google_golang_org.grpc.resolver.manual (Resolver)

/-- `wp_method_call` at the method `m` of `t` (the plain one rewrites the first method value in the
goal, which may be one in a hypothesis: the wrapper's `UpdateState` contract). -/
local macro "wp_mcall" t:term:max m:term:max : tactic =>
  `(tactic| (rw [MethodUnfold.method_unfold (t := $t) (m := $m)]; (try iPkgInit)))

/-- `Build` parses round robin's service config through grpc's wrapper (`grpcScOk`: no error), sets
the manual resolver's initial state to `state()` (`InitialState`, unlocked) and builds the manual
resolver: under its mutex, its `BuildCallback` (empty), its `cc` set to the wrapper (both halves:
the state's and the lock invariant's), the initial state sent to the wrapper (`UpdateState`, whose
error goes to the forked `UpdateStateCallback`, empty), and the manual resolver returned. Closing
it runs its `CloseCallback` (empty) and gives the state back. -/
theorem resolver.EtcdManualResolver.Build.wp_proof
    (wp_state : resolver.EtcdManualResolver.state.spec (GF := GF) (hG := hG)) :
    resolver.EtcdManualResolver.Build.spec (GF := GF) (hG := hG) := by
  intro r eps tgt ccv opts
  wp_start as ⟨Hst, #Hcc, %Hpl⟩
  iunfold etcdResolverSt at Hst
  icases Hst with ⟨%mr, %sl, %sc, %cc0, %ls, %Hrnn, HR, Hend, #Hsl, Hsc, #Hsco, #Hfix, Hcc0, Hls⟩
  iunfold grpcResolverCCOk at Hcc
  icases Hcc with ⟨%ii, %Hccv, %_, #HUpd, #HParse⟩
  subst Hccv
  wp_auto
  wp_apply HParse $$ [] as %p ⟨%Hpnn, #Hp⟩
  · ipureintro; left; rfl
  iunfold grpcScOk at Hp
  icases Hp with (%Hnull | ⟨%scfg, %js, #Hpr, #Hsc0, %Hjs⟩)
  · exact absurd Hnull Hpnn
  iStructNamed Hpr
  wp_auto
  -- `r.state()`, on a copy of `*r` (half of each field)
  icases (typedPointsto_half_split _ _ 1).1 $$ Hend with ⟨Hend1, Hend2⟩
  icases (typedPointsto_half_split _ _ 1).1 $$ Hsc with ⟨Hsc1, Hsc2⟩
  ihave Hrv : r ↦{DFrac.own (Qp.half 1)}
      ({ Resolver' := mr, endpoints' := sl, serviceConfig' := p } : EtcdManualResolver) $$ [HR Hend1 Hsc1]
  · iapply typedPointsto_combine _ _ _ Hrnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_mcall (go.GoType.PointerType EtcdManualResolver.ty) go!"state"
  wp_auto
  wp_apply wp_state $$ [] as %st #Hstok
  · iframe #
    isplitr
    · iunfold grpcScOk; iright; iexists scfg, js; iframe #; ipureintro; exact Hjs
    ipureintro; exact Hpl
  iStructNamed Hrv
  wp_auto
  -- `InitialState(st)`: `lastSeenState` set to a fresh copy of `st`
  wp_mcall (go.GoType.PointerType Resolver.ty) go!"InitialState"
  wp_auto
  rename_i sptr
  -- the manual resolver's `Build`
  wp_mcall (go.GoType.PointerType Resolver.ty) go!"Build"
  wp_auto
  iunfold manualResolverFix at Hfix
  icases Hfix with ⟨#Hmu, #Hsch, ⟨%fB, #HfB, #HB⟩, ⟨%fU, #HfU, #HU⟩, ⟨%fN, #HfN, #HN⟩, ⟨%fC, #HfC, #HC⟩⟩
  wp_apply wp_with_defer as %defer defer
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, HL⟩
  iunfold manualResolverLockInv at HL
  icases HL with ⟨%cc1, Hcc1⟩
  wp_apply HB
  icombine Hcc0 Hcc1 gives %Hcceq
  subst Hcceq
  ihave Hccf := (typedPointsto_half_split _ _ 1).2 $$ [Hcc0 Hcc1]
  · iframe
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ s with ⟨s, %Hsnn⟩
  simp only [Hsnn, decide_false, Bool.not_false]
  wp_auto
  wp_apply HUpd $$ [] as %err -
  · iframe #
  try wp_auto
  wp_apply wp_fork
  · iapply HU
    inext
    ipureintro; exact isPanic_intoVal _
  · icases (typedPointsto_half_split _ _ 1).1 $$ Hccf with ⟨Hcc0, Hcc1⟩
    wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [Hlocked Hcc1]
    · iframe Hmu Hlocked
      iunfold manualResolverLockInv
      iexists _
      iframe
    ihave Hend := (typedPointsto_half_split _ _ 1).2 $$ [endpoints Hend2]
    · iframe
    ihave Hsc := (typedPointsto_half_split _ _ 1).2 $$ [serviceConfig Hsc2]
    · iframe
    iapply HΦ
    isplitr
    · ipureintro; rfl
    unfold grpcResolverBuilt
    iexists _
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %o !> %Φ' - HΦ'
      dsimp only
      wp_mcall (go.GoType.PointerType Resolver.ty) go!"ResolveNow"
      wp_auto
      wp_apply HN
      iapply HΦ'
      itrivial
    iintro %Φ' HΦ'
    dsimp only
    wp_mcall (go.GoType.PointerType Resolver.ty) go!"Close"
    wp_auto
    wp_apply HC
    iapply HΦ'
    iunfold etcdResolverSt
    iexists mr, sl, p, GoInterface.ok ii, s_ptr
    iframe Resolver Hend Hsc Hcc0 Hls Hsl
    isplitr
    · ipureintro; exact Hrnn
    isplitr
    · iunfold grpcScOk; iright; iexists scfg, js; iframe #; ipureintro; exact Hjs
    iunfold manualResolverFix
    iframe #

end proof

end EtcdGrove
end Perennial
