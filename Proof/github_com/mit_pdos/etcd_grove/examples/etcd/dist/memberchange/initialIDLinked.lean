/- Reconstruct an original voter's ID from the deployment, independent of
   the membership response being checked. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [memberchange.Assumptions]
variable [_root_.Perennial.sort.Assumptions] [_root_.Perennial.crypto.sha1.Assumptions]
variable [encoding.binary.Assumptions]

set_option maxHeartbeats 1200000 in
theorem initialID.wp_proof (v : deployment.Deployment) (m : Member)
    (hfips : crypto.fips140.GodebugFips140Off)
    (hp : Net.addrOk m.peer = true) (hb : m.peer.length ≤ typed.maxLen) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership }}
      (App (App (Val (@! memberchange.initialID)) (Val #v)) (Val #m.val))
    {{ RET #(memberId (go!"http://" ++ m.peer) v.Token'); True }} := by
  unfold memberId
  iintro %Φ #Hpkg HΦ
  wp_func_call
  wp_auto
  wp_apply wp_slice_literal (V := _root_.Perennial.net.url.URL) [membership.urlHttp m.peer]
  isplitr
  · ipureintro; rfl
  iintro %usl ⟨Husl, -⟩
  imod ownSlice_persist _ _ _ $$ Husl with #Husl
  wp_auto
  have hlen : (go!"http://" ++ m.peer).length < 2 ^ 61 := by
    simp only [typed.maxLen] at hb; simp; omega
  wp_apply (membership.wp_NewMemberOne m.name _ m.peer v.Token' hfips (urlHttp_plain _ hp) hlen)
    $$ [] as %mp %mv ⟨Hmp, %Hid⟩
  · iframe #
  rw [Hid (urlHttp_plain _ hp)]
  iapply HΦ
  ipureintro; trivial

end Perennial.EtcdGrove.etcd_dist
end
