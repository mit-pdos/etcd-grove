/-
`fmt.Sprintf("feature gates: %v", f.enabled)`, the last log line of `SetFromMap` (`pkg/featuregate/feature_gate.go:246`).
`f.enabled` is an `atomic.Value` passed by value, a struct whose field holds the map of the features set. Go prints it by
reflection (`printValue`: the struct's field, the interface, the map with its keys sorted), calls no method (the field is
unexported) and only reads the map, which nothing writes.

It is not provable of a map of any size: `fmtsort.Sort` calls `slices.SortStableFunc`,
whose block size overflows an `int` from `5 * 2 ^ 60` entries on, and the code then indexes out of range. The triple
here asks for at most `2 ^ 62`, the bound of Perennial's specs.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
public import Perennial.Proof.fmt.AtomicValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

/-- `fmt.Sprintf("feature gates: %v", v)` of an `atomic.Value` `v` holding a read-only `map[Feature]bool` of at most `2 ^ 62`
entries returns some string. -/
theorem featuregate.wp_sprintfEnabled (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (em : Loc) (sl : GoSlice) (E : GMap GoString Bool) (hE : GMap.size E ≤ 2 ^ 62) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ em ↦$□ E ∗
      sl ↦* [interface.mkOk _root_.Perennial.sync.atomic.Value.ty
        #({ v' := interface.mkOk featuregate.enabledTy #em } : _root_.Perennial.sync.atomic.Value)] }}
    (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #(go!"feature gates: %v"))) (Val #sl))
  {{ (s : GoString), RET #s; True }} := by
  haveI : go.NotLayoutModelled _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty :=
    ⟨by simp [_root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty, go.layoutModelled, go.layoutModelledNames]⟩
  obtain ⟨l, hl, hp⟩ := _root_.Perennial.fmt.exists_sorted_entries (lt := go.GoStringLt)
    ⟨go.goStringLt_irrefl, fun _ _ _ => go.goStringLt_trans, fun _ _ => go.goStringLt_eq_of_not_lt⟩ E
  obtain ⟨R, hR, h⟩ := _root_.Perennial.fmt.holds_stored (GF := GF)
    (F := _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty) em DFrac.discard E l hE hl hp
  iintro %Φ ⟨#Hpkg, #Hm, Hsl⟩ HΦ
  iapply (_root_.Perennial.fmt.Sprintf_atomicValue_of wp_Sprintf (go!"feature gates: ") (go!"feature gates: %v") (by decide) rfl _ _ R sl (DFrac.own 1) h) $$ [Hsl]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply hR.2
    unfold _root_.Perennial.reflect.ownMapOrNil
    ileft
    iexact Hm
  inext
  iintro -
  iapply HΦ
  itrivial

end spec

end EtcdGrove
end Perennial
