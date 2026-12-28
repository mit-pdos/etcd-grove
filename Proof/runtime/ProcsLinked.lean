/-
**`runtime.GOMAXPROCS.law` and `runtime.NumCPU.law` (`Spec/go_etcd_io/etcd/server/v3/embed/print.lean`) from Perennial's Go models**
(mit-pdos/perennial#777, in the pin since `3fb1bba0f`; p2-mainlibs, 2026-12-28): `runtime.wp_GOMAXPROCS` at `n = 0` (its premise `n < 2^31 - 31`) and
`runtime.wp_NumCPU` (`Perennial/Proof/runtime/Link.lean`). Both laws say only that some integer comes back, which is what Perennial's specs say.
Linking tier (it applies a `Link`'s results).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.print
public import Perennial.Proof.runtime.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- `runtime.GOMAXPROCS(0)` returns some integer: Perennial's `runtime.wp_GOMAXPROCS`. -/
theorem runtime.GOMAXPROCS.law_holds : runtime.GOMAXPROCS.law (GF := GF) (hG := hG) := by
  iintro %Φ - HΦ
  wp_apply _root_.Perennial.runtime.wp_GOMAXPROCS (W64 0) as %k -
  · ipureintro; decide
  iapply HΦ
  itrivial

/-- `runtime.NumCPU()` returns some integer: Perennial's `runtime.wp_NumCPU`. -/
theorem runtime.NumCPU.law_holds : runtime.NumCPU.law (GF := GF) (hG := hG) := by
  iintro %Φ - HΦ
  wp_apply _root_.Perennial.runtime.wp_NumCPU as %k -
  iapply HΦ
  itrivial

end linked

end EtcdGrove
end Perennial
