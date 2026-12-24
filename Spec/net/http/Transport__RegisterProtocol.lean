/-
`(*http.Transport).RegisterProtocol`'s spec (p2-su-tt, 2026-12-24).
-/
module

public import Proof.net.http.AltProtos
public import Proof.net.http.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`t.RegisterProtocol(scheme, rt)`** (`transport.go:904`) of a transport not yet shared, for a scheme but `http/2`
and `http/3` that is not registered (`M !! scheme = none`: Go panics on a registered one): the registered protocols are
a fresh map, `M` with `scheme` at `rt`. -/
abbrev http.Transport.RegisterProtocol.spec : Prop :=
  ∀ (t : Loc) (scheme : GoString) (rt v : GoInterface) (M : GMap GoString GoInterface),
  scheme ≠ go!"http/2" → scheme ≠ go!"http/3" → M !! scheme = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗
      structFieldRef _root_.Perennial.net.http.Transport go!"altMu" t ↦ zero_val _root_.Perennial.sync.Mutex ∗
      sync.atomic.ownValue (structFieldRef _root_.Perennial.net.http.Transport go!"altProto" t) (DFrac.own 1) v ∗
      http.altProtosAt v M }}
    (App (App (Val (t @!! go.GoType.PointerType _root_.Perennial.net.http.Transport.ty @!! go!"RegisterProtocol")) (Val #scheme)) (Val #rt))
  {{ (m : Loc), RET #();
      structFieldRef _root_.Perennial.net.http.Transport go!"altMu" t ↦ zero_val _root_.Perennial.sync.Mutex ∗
      sync.atomic.ownValue (structFieldRef _root_.Perennial.net.http.Transport go!"altProto" t) (DFrac.own 1)
        (interface.mkOk (go.GoType.MapType go.string _root_.Perennial.net.http.RoundTripper.ty) #m) ∗
      m ↦$ GMap.insert scheme rt M }}

end spec

end EtcdGrove
end Perennial
