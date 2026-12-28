/- A queued Lock can return a header later than its key's creation.
   Read the key before Unlock to obtain the creation actually being
   tested. Expiration is possible even before this first read. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AfterReleaseLinked

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency client
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Only the nonempty case supplies a creation revision for Unlock. -/
def beforeUnlockReply (γ : KMNames) (resp : Loc) : IProp GF :=
  iprop(∃ sl : GoSlice,
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    (⌜sl.len = W64 0⌝ ∨ ∃ (p : Loc) (c : w64),
      ⌜sl.len = W64 1 ∧ 1 ≤ sint.Z c⌝ ∗ sl ↦*□ [p] ∗
      structFieldRef mvccpb.KeyValue go!"CreateRevision" p ↦□ c ∗ kmReachedAt γ c))

/-- The observed log already includes the key's creation. Its lower
bound can be passed to the delete, even if the key is later recreated. -/
theorem beforeUnlockReply_of_point (γ : KMNames) (pfx key : GoString) (r : w64) (resp : Loc) :
    pointReply (GF := GF) (EM := etcdModelOfKV γ) pfx key r resp ⊢ beforeUnlockReply γ resp := by
  unfold pointReply beforeUnlockReply
  rw [etcdModelOfKV_etcdState]
  iintro ⟨%R, %s, %sl, -, -, #Hs, -, #Hsl, Hdata⟩
  iexists sl
  iframe Hsl
  icases Hdata with (%Hnil | ⟨%p, %v, %Hv, #Hps, #Hval⟩)
  · ileft; ipureintro; exact Hnil.1
  ihave %Hrevs := kmEtcdState_revs γ R pfx s $$ Hs
  obtain ⟨hpos, hc, hm, -⟩ := Hrevs v Hv.2.1
  iunfold kvValAt at Hval
  icases Hval with ⟨%ks, %vs, -, -, #Hcreated, -⟩
  iright
  iexists p, v.createRev
  iframe Hps Hcreated
  isplitr
  · ipureintro; exact ⟨Hv.1, by omega⟩
  ihave ⟨%L, #HL, %HR⟩ := kmEtcdState_elim γ R pfx s $$ Hs
  ihave ⟨%l, #Hl, %Hp⟩ := kmLog_lb γ L $$ HL
  have hlen := Hp.length_le
  simp only [List.length_cons] at hlen
  unfold kmReachedAt
  iexists l
  iframe Hl
  ipureintro; omega

/-- A linearizable point read of the key returned by Lock. The caller
uses the singleton branch with LockServer.wp_UnlockNetwork. -/
theorem wp_Get_before_unlock (γ : KMNames) (kv ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (pfx key : GoString) (r : w64)
    (hp : pfx <+: key) (hk : key.length ≤ 2 ^ 28) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV (EM := etcdModelOfKV γ) kv pfx ∗ etcdReached (EM := etcdModelOfKV γ) r }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ beforeUnlockReply γ resp) }} := by
  iintro %Φ ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hr⟩ HΦ
  iapply wp_Get_point (EM := etcdModelOfKV γ) kv ctx cs pfx key r hp hk $$ [Hlt] [HΦ]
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
  iapply beforeUnlockReply_of_point γ pfx key r resp $$ Hrsp

end Perennial.EtcdGrove.etcd_dist_client
