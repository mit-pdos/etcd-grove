/- Build the lock and election client from the KV and watch endpoints. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderTxnLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderDeleteLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.KMGet
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.context.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency client etcd_dist etcdstart
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [api_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem isQueueKV_of_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames)
    (pfx : GoString) (hp : pfx ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      kmInv γ ∗ ctxErrClientAll ∗ sortNamesOk ⊢
      isQueueKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hinv, #Hall, #Hsn⟩
  unfold isQueueKV
  iintro !> %ci %cd %key %sl %gs %lo %Φ !> ⟨Hlt, #Hctx, #Hmd, #Hopts, #Hlo, %Hpre⟩ HΦ
  obtain ⟨Hnp, Ht, Hx, Hlin, Hsz⟩ := Hpre
  ihave #Hsi := sortNamesIf_of_ok (opGetModel key gs).base.sortSet $$ Hsn
  iunfold ctxErrClientAll at Hall
  ihave #Hce := Hall $$ %ci %cd Hctx
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
  ihave #Hor := optsAt_res sl gs iprop(True) $$ Hopts
  iapply (kv_get_km api γ false pfx hp ci cd key sl gs iprop(True) lo Hnp Ht Hx Hlin Hsz)
    $$ [Hlt] [HΦ]
  · (try iframe Hlt)
    iframe #
  inext
  iintro %resp %err ⟨Hlt, -, #Hres, -⟩
  iapply HΦ
  iframe Hlt
  iapply (kvGetResultC_R (EM := etcdModelOfKV γ)) $$ Hres

variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

private theorem locks_watch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    Watch_dist.spec (GF := GF) (hG := hG) :=
  Watch_dist.wp_proof client.v3.watcher.wp_Watch context.wp_ErrAny

/-- The client created for the competition supplies every KV operation and the
watch used to retry. The KV and watcher fields belong to that same client. -/
theorem locksClient_of_new_preserving [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [π : NetProtoGS] (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF) (Γ : DistView)
    (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hkeep : ContenderWrites γ) (hl : γ.kv.lm = .revocable)
    (pfx : GoString) (hp : pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ⊢ locksClient γ cl pfx := by
  iintro ⟨#Pc, #Ppb, #Pctx, #Prpc, #Hcl, #Hnp, #Hms, #Ht, #Hinv, #H1⟩
  have wp_Watch : Watch_dist.spec (GF := GF) (hG := hG) := locks_watch
  ihave #Hall : ctxErrClientAllW (GF := GF) $$ []
  · iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl eps (tableWEnv Γ eps t V) Γ $$ [$Hcl $Hnp $Hms]
  ihave ⟨%w, #Hwc⟩ := watchClient_of_new cl eps (tableWEnv Γ eps t V) Γ $$ [$Hcl $Hnp $Hms]
  ihave #Hkw := kvWatcherW_of_dist wp_Watch cl w eps t V Γ hne $$ [$Pc $Ppb $Pctx $Hwc $Ht]
  ihave #Hs := isKv_of_kvClientAt cl api eps (tableWEnv Γ eps t V) Γ hauth $$ Hkv
  ihave #Hl := isKvL_of_kvClientAt cl api eps (tableWEnv Γ eps t V) Γ hauth $$ Hkv
  ihave ⟨%cx, %cd, #Hf, #Hctx, #Hmd⟩ := isNewClient_context cl eps (tableWEnv Γ eps t V) $$ Hcl
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  iunfold watchClientAt at Hwc
  icases Hwc with ⟨-, -, #HW, -⟩
  ihave #HK : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]; iexact Hs
  ihave #HL : isKvL (GF := GF) api γ.kv none false $$ []
  · rw [hγ]; iexact Hl
  ihave #Hw : kvWatcherW (GF := GF) w γ.kv $$ []
  · rw [hγ]; iexact Hkw
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iexact Hall
  ihave #Hget := isQueueKV_of_km api γ pfx hp $$ [$Pc $HK $Hinv $Hce $Hsn]
  ihave #Htxn := isContenderTxnKV_of_km_preserving api γ hkeep hl pfx $$ [$Pc $HK $HL $Hinv $H1 $Hce]
  ihave #Hdel := isContenderDeleteKV_of_km_preserving api γ hkeep pfx $$ [$Pc $HK $Hinv $H1 $Hce]
  unfold locksClient contenderOps queueClient
  isplitl []
  · iexists kvIfaceOf api, cx, cd
    iframe HKV Hf Hctx Hmd Hget Htxn Hdel
  iexists kvIfaceOf api, w
  iframe HKV Hget HW Hw Hinv

theorem locksClient_of_new [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [π : NetProtoGS] (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF) (Γ : DistView)
    (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (P : GoString → Prop) (hW : γ.W = onePutLog P) (hl : γ.kv.lm = .revocable)
    (pfx : GoString) (hp : pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ⊢ locksClient γ cl pfx :=
  locksClient_of_new_preserving hAs cl eps t V Γ hauth γ hγ (ContenderWrites.of_fence γ P hW) hl pfx hp hne

end Perennial.EtcdGrove.etcd_dist_client

#print axioms Perennial.EtcdGrove.etcd_dist_client.locksClient_of_new
