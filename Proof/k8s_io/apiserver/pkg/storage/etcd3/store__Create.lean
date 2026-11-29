/-
Lean-first (no Rocq counterpart).

The proof of `(*store).Create`: `store.CreateG.spec` (the proof, `store__CreateG.lean`) with the caller's
update `k8sAu1` at each member, whose law is `k8sAu1_kvAu1` at the store's transaction (`stepOk_create`).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__Create
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__CreateG
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Steps
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__prepareKey


@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 16384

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

theorem store.Create.wp_proof
    (wp_CreateG : store.CreateG.spec (GF := GF) (hG := hG)) :
    store.Create.spec (GF := GF) (hG := hG) := by
  intro _ Obj _ sp c ci cd key obj o rv out o0 rv0 k Ψ hk hkl hosz hrv
  have hpfx : c.pfx <+: c.pathPrefix ++ k := prepareKeyM_prefix _ _ _ _ _ hk
  exact wp_CreateG Obj sp c ci cd key obj o rv out o0 rv0 k Ψ
    (fun x => k8sAu1 x c (fun s => (s.create (E := Empty) (c.pathPrefix ++ k) o 0).1) Ψ) hk hkl hosz hrv
    (fun v x _ hdv => by
      iintro HAU
      unfold kvOpAu1 rdFacts
      iapply (k8sAu1_kvAu1 x c _ _ Ψ (stepOk_create c _ v o hpfx hdv) trivial
        (fun σ hw => keysIn_optPut _ _ _ _ _ hpfx σ hw.1)
        (fun σ _ => kvOne_optPut _ _ _ _ σ)) $$ HAU)

end proof

end k8s
end EtcdGrove
end Perennial
