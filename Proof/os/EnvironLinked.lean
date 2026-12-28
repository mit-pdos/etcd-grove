/-
`os.Environ`'s linked result, as `GetenvLinked.lean`: its proof over `syscall.Environ`'s, over
`syscall.envAt`'s.
-/
module

public import Proof.os.Environ
public import Proof.syscall.Environ
public import Proof.syscall.envAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.os.Assumptions]

theorem os.Environ.wp_linked : os.Environ.spec (GF := GF) (hG := hG) :=
  os.Environ.wp_proof (syscall.Environ.wp_proof syscall.envAt.wp_proof)

end linked

end EtcdGrove
end Perennial
