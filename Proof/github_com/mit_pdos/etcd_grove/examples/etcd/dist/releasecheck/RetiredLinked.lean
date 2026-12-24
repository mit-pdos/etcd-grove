/- Reject exactly the old creation after release. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AfterReleaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.releasecheck

open Iris Iris.BI Iris.ProofMode Net client EtcdGrove.concurrency etcd_dist etcd_dist_client
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]

theorem releasePointClient_of_new [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (key : GoString) (hp : key ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kmInv γ ⊢
    ∃ kv : GoInterfaceOk, clientKVAddr cl ↦□ GoInterface.ok kv ∗
      isQueueKV (EM := etcdModelOfKV γ) kv key := by
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hms, #Hinv⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave #Hsn := sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hms]
  ihave #HK := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  iexists kvIfaceOf api
  iframe HKV
  iapply isQueueKV_of_km api γ key hp $$ []
  rw [hγ]
  iframe #

theorem checkRetired.wp_proof (γ : KMNames) (cl : Loc) (kv ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (sl : GoSlice) (pfx key : GoString)
    (c r : w64) (hp : pfx <+: key) (hk : key.length ≤ 2 ^ 28) (hc : sint.Z c ≤ sint.Z r) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck ∗
     levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ sl ↦*□ key ∗
     clientKVAddr cl ↦□ GoInterface.ok kv ∗ isQueueKV (EM := etcdModelOfKV γ) kv pfx ∗
     etcdReached (EM := etcdModelOfKV γ) r ∗ notLeaderAt (EM := etcdModelOfKV γ) pfx key c r }}
    (App (App (App (App (Val (@! checkRetired)) (Val #(GoInterface.ok ctx))) (Val #cl)) (Val #sl)) (Val #c))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hctx, #Hmd, #Hkey, #Hkv, #Hq, #Hr, Hno⟩
  wp_auto
  wp_apply wp_bytes_to_string sl key DFrac.discard $$ [Hkey] as -
  · iexact Hkey
  wp_apply (wp_Get_after_release kv ctx cs pfx key c r hp hk hc) $$ [Hlt Hno]
    as %resp %err ⟨Hlt, Hres⟩
  · iframe # ∗
  icases Hres with (%Hne | ⟨%He, Hret⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok i => wp_auto; iapply HΦ; iexact Hlt
  subst err
  iunfold retiredReply at Hret
  icases Hret with ⟨%s, #Hs, Hdata⟩
  wp_auto
  icases Hdata with (%Hnil | ⟨%p, %v, %Hv, #Hps, #Hval⟩)
  · rw [Hnil]
    wp_auto
    iapply HΦ; iexact Hlt
  obtain ⟨Hlen, Hne⟩ := Hv
  iunfold kvValAt at Hval
  icases Hval with ⟨%ks, %vs, -, -, #Hcr, -⟩
  rw [Hlen]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len from by rw [Hlen]; decide)]
  wp_apply wp_load_slice_index s (sint.Z (W64 0)) [p] DFrac.discard p (by decide) $$ [Hps] as -
  · iframe Hps; ipureintro; rfl
  rw [decide_eq_false Hne]
  wp_auto
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.releasecheck
