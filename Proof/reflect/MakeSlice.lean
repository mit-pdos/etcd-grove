/-
The trust boundary of `reflect.MakeSlice` (see its spec).
It takes the reflection extension (2026-12-23): the translated body's `reflectcore` operations have no
step without it (`notes/axiom-review/reflect-stuck.md`).
-/
module

public import Spec.reflect.MakeSlice

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

axiom reflect.MakeSlice.wp_proof [HasExt reflectExt] [_root_.Perennial.reflect.Assumptions] : reflect.MakeSlice.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
