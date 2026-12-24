/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/types/URLs__String.lean`: `StringSlice`, then `strings.Join`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__String
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlice
public import Perennial.Spec.strings.Join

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
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.URLs.String.wp_proof
    (hSlice : types.URLs.StringSlice.specP (GF := GF) (hG := hG))
    (hJoin : strings.Join.spec (GF := GF) (hG := hG)) :
    types.URLs.String.spec (GF := GF) (hG := hG) := by
  intro sl us Hplain Hlen
  wp_start as #Hus
  ihave #Hstrp : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply hSlice sl us Hplain $$ [] as %out ⟨Hout, -⟩
  · iframe #
  wp_apply hJoin out _ (DFrac.own 1) go!"," $$ [Hout] as -
  · iframe #; iframe; ipureintro; exact Hlen
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
