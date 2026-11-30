/- Lean-first (no Rocq counterpart).

`callD.spec` (`call` on the shared KV) is an instance of `call`'s one spec, `call.specG` (proved once,
`callG.lean`; k8s-dist K8-59): its families are `k8s_dist.k8sAu1D`/`k8sAuRWD` (`callPreD_eq`), their laws
`k8sAu1D_optPut` and `k8sAuRWD_laws` (the share admits every change, `∀ ch, okS ch`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.callD
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.callG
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

theorem callD.wp_proof (wp_callG : call.specG (GF := GF) (hG := hG)) :
    callD.spec (GF := GF) (hG := hG) := by
  intro _ _ sp c eD eU x W _ Φu Q QL PL okS hc hrp hdi hvi hAs hse htb hnr hokS hkey hpp hx hvl hD1 hQ hQL hQLP hQLr
  have hpfx : c.pfx <+: mkeyL x.Key' := hpp ▸ prepareKeyM_prefix _ _ _ _ _ hkey
  rw [k8s_dist.callPreD_eq]
  iintro %Φ Hpre HΦ
  iapply (wp_callG sp c eD eU x W Φu Q QL PL _ _ _ hc hrp hdi hvi hAs hse htb hnr hkey hpp hx hvl hD1
    hQ hQL hQLP
    (fun v sv _ hdv => k8s_dist.k8sAu1D_optPut sv c okS hokS (createStep x) (mkeyL x.Key') v
      (k8s_dist.regP_mkeyL _) hpfx (stepOk_create c (mkeyL x.Key') v (mkObj x) hpfx hdv) Φu)
    (k8s_dist.k8sAuRWD_laws c okS hokS (mkeyL x.Key') (k8s_dist.regP_mkeyL _) _ W Φu)
    (k8s_dist.k8sAuRWD_laws c okS hokS (mkeyL x.Key') (k8s_dist.regP_mkeyL _) _ W Φu)) $$ Hpre
  iintro !> %y ⟨Htt, Hr, #Hc, %Hpv⟩
  iapply HΦ
  iframe Htt Hr
  isplitl
  · iapply callCompOk_room x QL y hQLr $$ Hc
  ipureintro; exact Hpv

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
