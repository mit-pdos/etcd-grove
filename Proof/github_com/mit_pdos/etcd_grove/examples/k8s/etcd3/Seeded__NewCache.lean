/- Lean-first (no Rocq counterpart).

`Seeded.NewCache.wp_proof`: `Seeded.NewCache` calls `newWCache` at the seeded store's revision.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seeded__NewCache
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.newWCache

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s_correctness
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Seeded)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem Seeded.NewCache.wp_proof (wp_newWCache : newWCache.spec (GF := GF) (hG := hG)) :
    Seeded.NewCache.spec (GF := GF) (hG := hG) := by
  intro c B s clients ops hf
  wp_start
  wp_auto
  wp_apply wp_newWCache c B _ _ s.st0'.rv' hf as %tbl Htbl
  iapply HΦ
  iframe

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
