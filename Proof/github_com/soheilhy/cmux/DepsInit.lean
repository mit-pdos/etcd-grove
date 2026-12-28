/-
What `cmux`'s initialization gives of the packages it imports that `HTTP1` calls.
-/
module

public import Proof.github_com.soheilhy.cmux.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode github_com.soheilhy

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]

/-- What `cmux` imports that its matchers call is initialized. -/
theorem cmux.deps_init :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ⊢
      isPkgInit pkg_id.io ∗ isPkgInit pkg_id.bufio ∗ isPkgInit pkg_id.net.http ∗ isPkgInit pkg_id.strings := by
  refine (isPkgInit_unfold_deps (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux).trans ?_
  show iprop(isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.io ∗ isPkgInit pkg_id.errors ∗ isPkgInit pkg_id.fmt ∗
    isPkgInit pkg_id.net ∗ isPkgInit pkg_id.sync ∗ isPkgInit pkg_id.time ∗ isPkgInit pkg_id.bufio ∗
    isPkgInit pkg_id.crypto.tls ∗ isPkgInit pkg_id.net.http ∗ isPkgInit pkg_id.strings ∗ True) ⊢ _
  iintro ⟨-, H1, -, -, -, -, -, H2, -, H3, H4, -⟩
  iframe

end init

end EtcdGrove
end Perennial
