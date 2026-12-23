/- `dgRefused` (#102 item 10): a request that `dgReq` cannot report accepted. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDowngrade
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem dgRefused.wp_proof (Ready : Loc → GoString → IProp GF) (wp_dgReq : dgReq.spec Ready) :
    dgRefused.spec Ready := by
  intro cl ep action ver
  wp_start as ⟨Hlt, Hcl, %Hq⟩
  obtain ⟨Hc, Hna, Hsz⟩ := Hq
  wp_auto
  wp_apply wp_dgReq cl ep action ver $$ [$Hlt $Hcl] as %ok ⟨Hlt, %Hok⟩
  · ipureintro; exact ⟨fun _ => Hna, Hsz⟩
  cases ok with
  | true => exact absurd (Hok rfl) (fun h => h.elim (fun h => Hna h.2) Hc)
  | false =>
    (try wp_auto)
    iapply HΦ
    iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
