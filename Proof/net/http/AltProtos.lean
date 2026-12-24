/-
**The registered protocols of an `*http.Transport`** (p2-su-tt, 2026-12-24): `http.altProtosAt`, what its `altProto`
(an `atomic.Value`) holds, the vocabulary of `RegisterProtocol`'s spec.
-/
module

public import Proof.net.http.Preds
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The registered protocols of a `Transport` whose `altProto` (an `atomic.Value`) holds `v`
(go1.27.3 `net/http/transport.go:107`: "of nil or map[string]RoundTripper"): none yet, or the map `M`, owned. -/
def http.altProtosAt (v : GoInterface) (M : GMap GoString GoInterface) : IProp GF :=
  iprop(⌜v = GoInterface.nil ∧ M = ∅⌝ ∨
    ∃ m : Loc, ⌜v = interface.mkOk (go.GoType.MapType go.string _root_.Perennial.net.http.RoundTripper.ty) #m⌝ ∗
      m ↦$ M)

end defs

end EtcdGrove
end Perennial
