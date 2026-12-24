/-
Observation of a probe target. The map owns the right to close its stop channel.
Monitors can keep observing the status they found even after that entry is gone.
-/
module

public import Spec.github_com.xiang90.probing.NewProber

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

local notation "pr" => github_com.xiang90.probing.prober
local notation "st" => github_com.xiang90.probing.status

/-- The mutex and the right to listen for cancellation survive removal. No
claim about the contents of the map, or whether the channel is open, survives. -/
def probing.observed (s : Loc) : IProp GF :=
  iprop(∃ (c : Loc) (γ : ChanNames),
    structFieldRef st go!"stopC" s ↦□ c ∗
    ownBroadcastChan c γ iprop(True) .Unknown ∗ ⌜s ≠ null⌝ ∗
    ∃ γs, sync.isMutex γs (structFieldRef st go!"mu" s) (probing.measurements s))

instance probing.observed_persistent (s : Loc) : Persistent (probing.observed (GF := GF) s) := by
  unfold probing.observed; infer_instance

/-- Status selects the entry present under the map lock. In particular, a
duplicate AddHTTP can leave a monitor observing an older target. -/
abbrev probing.prober.Status.spec : Prop :=
  ∀ (p : Loc) (id : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗
       ∃ γ, sync.isMutex γ (structFieldRef pr go!"mu" p) (probing.targets p) }}
      (App (Val (p @!! go.GoType.PointerType github_com.xiang90.probing.prober.ty @!! go!"Status")) (Val #id))
    {{ (v e : GoInterface), RET (PairV #v #e);
        ⌜e ≠ interface.nil⌝ ∨ ∃ s : Loc, ⌜e = interface.nil ∧
          v = interface.mkOk (go.GoType.PointerType github_com.xiang90.probing.status.ty) #s⌝ ∗ probing.observed s }}

abbrev probing.status.Health.spec : Prop :=
  ∀ s : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s }}
      (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"Health")) (Val #()))
    {{ (b : Bool), RET #b; True }}

abbrev probing.status.SRTT.spec : Prop :=
  ∀ s : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s }}
      (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"SRTT")) (Val #()))
    {{ (d : w64), RET #d; True }}

abbrev probing.status.Err.spec : Prop :=
  ∀ s : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s }}
      (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"Err")) (Val #()))
    {{ (e : GoInterface), RET #e; http.errStrOk e }}

abbrev probing.status.ClockDiff.spec : Prop :=
  ∀ s : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s }}
      (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"ClockDiff")) (Val #()))
    {{ (d : w64), RET #d; True }}

abbrev probing.status.StopNotify.spec : Prop :=
  ∀ s : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s }}
      (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"StopNotify")) (Val #()))
    {{ (c : Loc), RET #c; ∃ γ, ownBroadcastChan c γ iprop(True) .Unknown }}

end spec

end EtcdGrove
end Perennial
