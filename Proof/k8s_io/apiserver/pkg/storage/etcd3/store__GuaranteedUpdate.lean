/-
Lean-first (no Rocq counterpart).

The proof of `(*store).GuaranteedUpdate`: `store.GuaranteedUpdateG.spec` (the proof, `store__GuaranteedUpdateG.lean`) with the caller's
updates `k8sAuRW` at the members, which meet its laws (`k8sAuRW_laws`).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__GuaranteedUpdate
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__GuaranteedUpdateG

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]

theorem store.GuaranteedUpdate.wp_proof
    (wp_GuaranteedUpdateG : store.GuaranteedUpdateG.spec (GF := GF) (hG := hG)) :
    store.GuaranteedUpdate.spec (GF := GF) (hG := hG) := by
  intro _ Obj _ E _ sp c ci cd key out o0 rv0 ign pp pr cx ca f uf W _ Φu k
  exact wp_GuaranteedUpdateG Obj E sp c ci cd key out o0 rv0 ign pp pr cx ca f uf W Φu k
    (fun x => k8sAuRW x c (updStep (c.pathPrefix ++ k) ign c.S.zero (c.S.preF pr) f) W Φu) (k8sAuRW_laws c _ _ W Φu)

end proof

end k8s
end EtcdGrove
end Perennial
