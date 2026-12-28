/- The ordinary client validates the endpoint and environment before
invoking backup.Run on the directory derived from that endpoint. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.proxyEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.os.GetenvLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2800000
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

theorem wp_RunBackup (addr : GoString) (ha : Net.addrOk addr = true) (R : IProp GF)
    (hRun : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"" →
      (∀ k ∈ http.proxyEnvKeys, Fs.fsEnv (L := hG.goose_localGS) k = go!"") →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗ R }}
        (App (App (Val (@! backup.Run)) (Val #addr)) (Val #(go!"/tmp/etcd-grove-backup-" ++ addr)))
      {{ (ok : Bool), RET #ok; True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ R }}
      (App (Val (@! client.RunBackup)) (Val #addr))
    {{ (r : client.Result), RET #r; True }} := by
  wp_start as HR
  wp_auto
  have hl := addrOk_length_le ha
  wp_apply (wp_AddrOk addr (by omega))
  rw [ha]
  wp_auto
  wp_apply (proxyEnvSet.wp_proof os.Getenv.wp_linked) as %px Hpx
  cases px
  rotate_left
  · wp_auto
    wp_apply ended.wp_proof as %r -
    iapply HΦ; itrivial
  simp only [Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  wp_apply os.Getenv.wp_linked
  wp_if_destruct
  rotate_left
  · wp_apply ended.wp_proof as %r -
    iapply HΦ; itrivial
  wp_func_call; wp_call; wp_auto
  iunfold http.noProxyEnv at Hpx
  icases Hpx with %hnp
  wp_apply (hRun (by assumption) hnp.get) $$ [HR] as %ok -
  · iframe HR
  cases ok
  · wp_auto
    wp_apply ended.wp_proof as %r -
    iapply HΦ; itrivial
  · wp_auto
    wp_apply checked.wp_proof as %r -
    iapply HΦ; itrivial

end Perennial.EtcdGrove.etcd_dist_client
end
