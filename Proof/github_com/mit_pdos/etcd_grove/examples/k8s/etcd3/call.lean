/- Lean-first (no Rocq counterpart).

`call.spec` (in process) is an instance of `call`'s one spec, `call.specG` (proved once, `callG.lean`; k8s-dist
K8-59): its families are `k8sAu1`/`k8sAuRW` (`callPre_eq`), their laws `k8sAu1_kvAu1` (as
`store.Create.wp_proof` gives `store.CreateG.spec`'s) and `k8sAuRW_laws`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.call
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.callG
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Steps
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.store__prepareKey

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)
open go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem call.wp_proof (wp_callG : call.specG (GF := GF) (hG := hG)) :
    call.spec (GF := GF) (hG := hG) := by
  intro _ _ sp c eD eU x W _ Φu Q QL PL hc hrp hdi hvi hAs hse htb hnr hkey hpp hx hvl hD1 hQ hQL hQLP
  have hpfx : c.pfx <+: mkeyL x.Key' := hpp ▸ prepareKeyM_prefix _ _ _ _ _ hkey
  rw [callPre_eq]
  iintro %Φ Hpre HΦ
  iapply (wp_callG sp c eD eU x W Φu Q QL PL _ _ _ hc hrp hdi hvi hAs hse htb hnr hkey hpp hx hvl hD1
    hQ hQL hQLP
    (fun v sv _ hdv => by
      iintro HAU
      unfold kvOpAu1 rdFacts
      iapply (k8sAu1_kvAu1 sv c _ _ Φu (stepOk_create c _ v (mkObj x) hpfx hdv) trivial
        (fun σ hw => keysIn_optPut _ _ _ _ _ hpfx σ hw.1)
        (fun σ _ => kvOne_optPut _ _ _ _ σ)) $$ HAU)
    (k8sAuRW_laws c _ _ W Φu) (k8sAuRW_laws c _ _ W Φu)) $$ Hpre
  iintro !> %y ⟨Htt, Hr, -⟩
  iapply HΦ
  isplitl [Htt]
  · iexact Htt
  iexact Hr

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
