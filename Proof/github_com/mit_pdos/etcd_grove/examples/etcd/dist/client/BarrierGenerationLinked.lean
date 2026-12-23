/- A point Get after Hold supplies a revision for Wait. A successful Wait
   rules out every generation at or below that revision, even if another
   goroutine creates a fresh barrier before the second Get. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AfterReleaseLinked
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.BarrierQueueLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client EtcdGrove.concurrency etcd_dist etcd_dist_client
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

section reads
variable [EM : EtcdModel GF]

/-- Record the actual Header.Revision of a successful point Get.
Use that revision as the lower bound of Barrier.Wait.wp_proofQueue. -/
theorem wp_Get_before_wait (kv ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (key : GoString) (lo : w64) (hk : key.length ≤ 2 ^ 28) (hlo : 0 ≤ sint.Z lo) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV kv key ∗ etcdReached lo }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ (R : w64) (sl : GoSlice), getRespRev resp R ∗ etcdReached R ∗
          structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
          ⌜0 ≤ sint.Z R ∧ sint.Z lo ≤ sint.Z R ∧ (sl.len = W64 0 ∨ sl.len = W64 1)⌝) }} := by
  iintro %Φ H HΦ
  iapply wp_Get_point kv ctx cs key key lo (List.prefix_refl _) hk $$ H [HΦ]
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  icases Hres with (%Hne | ⟨%He, Hr⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact He
  iunfold pointReply at Hr
  icases Hr with ⟨%R, %s, %sl, #Hrev, #HR, -, %Hle, #Hsl, Hdata⟩
  iexists R, sl
  iframe Hrev HR Hsl
  icases Hdata with (%Hnil | ⟨%p, %v, %Hv, -⟩)
  · ipureintro; exact ⟨Int.le_trans hlo Hle, Hle, Or.inl Hnil.1⟩
  · ipureintro; exact ⟨Int.le_trans hlo Hle, Hle, Or.inr Hv.1⟩

end reads

/-- Fields read by len(after.Kvs) != 0 && after.Kvs[0].CreateRevision <= before.
The slice is either empty or contains the single, strictly newer generation. -/
def barrierGeneration (resp : Loc) (before : w64) : IProp GF :=
  iprop(∃ sl : GoSlice,
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    (⌜sl.len = W64 0⌝ ∨ ∃ (p : Loc) (created : w64), sl ↦*□ [p] ∗
      structFieldRef mvccpb.KeyValue go!"CreateRevision" p ↦□ created ∗
      ⌜sl.len = W64 1 ∧ sint.Z before < sint.Z created⌝))

section reads
variable [EM : EtcdModel GF]

theorem barrierGeneration_of_point (key : GoString) (before r : w64) (resp : Loc)
    (hle : sint.Z before ≤ sint.Z r) :
    etcdAbsent (GF := GF) key key r ∗ pointReply key key r resp ⊢
      barrierGeneration resp before := by
  unfold etcdAbsent pointReply barrierGeneration
  iintro ⟨⟨%t, #Ht, %Habs⟩, %R, %s, %sl, -, -, #Hs, %Hle, #Hsl, Hdata⟩
  iexists sl
  iframe Hsl
  icases Hdata with (%Hnil | ⟨%p, %v, %Hv, #Hps, #Hval⟩)
  · ileft; ipureintro; exact Hnil.1
  ihave %Hback := etcdState_create_persist R r key s t $$ [$Hs $Ht]
  iunfold kvValAt at Hval
  icases Hval with ⟨%ks, %vs, -, -, #Hcreated, -⟩
  iright
  iexists p, v.createRev
  iframe Hps Hcreated
  ipureintro
  refine ⟨Hv.1, ?_⟩
  apply Int.lt_of_not_ge
  intro hold
  obtain ⟨w, hw, hwk, -⟩ := Hback v Hv.2.1 (Int.le_trans hold hle) Hle
  exact Habs w hw (hwk.trans Hv.2.2.1)

/-- Read with the successful Wait's revision as floor. A failed RPC
does not yield any assertion about the key. -/
theorem wp_Get_after_wait (kv ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (key : GoString) (before r : w64) (hk : key.length ≤ 2 ^ 28) (hle : sint.Z before ≤ sint.Z r) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV kv key ∗ etcdReached r ∗ etcdAbsent key key r }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ barrierGeneration resp before) }} := by
  iintro %Φ ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hr, #Ha⟩ HΦ
  iapply wp_Get_point kv ctx cs key key r (List.prefix_refl _) hk $$ [Hlt] [HΦ]
  · iframe Hlt Hctx Hmd Hkv Hr
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  icases Hres with (%Hne | ⟨%He, Hrsp⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact He
  iapply barrierGeneration_of_point key before r resp hle $$ [$Ha $Hrsp]

end reads

variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]

/-- The same direct client that constructs the barrier performs both
linearizable point reads on the same history. -/
theorem barrierPointClient_of_new [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (key : GoString) (hp : key ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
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

end Perennial.EtcdGrove.recipes
