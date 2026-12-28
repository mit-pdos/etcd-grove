/-
`envagree.Check`'s linked result: its proof over `os.Environ`'s and `os.Getenv`'s.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.osfs.envagree.Check
public import Proof.os.EnvironLinked
public import Proof.os.GetenvLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.osfs

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : envagree.Assumptions]

theorem envagree.Check.wp_linked : envagree.Check.spec (GF := GF) (hG := hG) :=
  envagree.Check.wp_proof os.Environ.wp_linked os.Getenv.wp_linked

end linked

#print axioms envagree.Check.wp_linked

end EtcdGrove
end Perennial
