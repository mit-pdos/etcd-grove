/- A successful point read after acquisition. Unlike the negative check
after release, the positive check needs to rule out expiry in between. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.CreationHistory

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AfterReleaseLinked
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvFence

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency client mvcc txn

/-- A stale Resign cannot remove a newly acquired key. Even an absent
key would make a positive old comparison fail. -/
theorem staleResign_unchanged (key : GoString) (old R : w64) (s : List EtcdKv)
    (hp : 0 < sint.Z old) (hna : ¬ HasKeyAt key old s) :
    runTxn R s (resignTxn key old) = (false, s, []) := by
  have h : cmpHolds s (createGuard key old) = false := by
    cases he : cmpHolds s (createGuard key old) with
    | false => rfl
    | true => exact False.elim (hna (createGuard_true key old s hp he))
  simp [runTxn, resignTxn, TxnModel.branch, h, runOps]

/-- When the two terms differ, the stale retry has an empty write set.
This uses the pre-state of the retry, so it makes no scheduling claim. -/
theorem staleResign_after_campaign (key : GoString) (old fresh R : w64)
    (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (hpos : 0 < sint.Z old)
    (hne : fresh ≠ old) (hnew : HasKeyAt key fresh s) :
    runTxn R s (resignTxn key old) = (false, s, []) := by
  apply staleResign_unchanged key old R s hpos
  obtain ⟨v, hv, hvk, hvc⟩ := hnew
  rintro ⟨w, hw, hwk, hwc⟩
  have h1 := findKey_of_mem_sorted hs hv
  have h2 := findKey_of_mem_sorted hs hw
  rw [hvk] at h1
  rw [hwk, h1] at h2
  cases h2
  exact hne (hvc.symm.trans hwc)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- A key is still live with the original creation at the new revision
unless the history includes a deletion of that key in between. -/
theorem held_until_read (γ : KMNames) (pfx k : GoString) (c a b : w64)
    (s : List EtcdKv) (hle : sint.Z a ≤ sint.Z b) (hp : pfx <+: k) :
    lockedAt (GF := GF) (EM := etcdModelOfKV γ) pfx k c a ∗ kmEtcdState γ b pfx s ⊢
      ∃ L : Log, kmLog γ L ∗ ⌜(sint.Z b).toNat < L.length ∧
        (noKeyDelete k (sint.Z a).toNat (sint.Z b).toNat L → HasKeyAt k c s)⌝ := by
  unfold lockedAt
  rw [etcdModelOfKV_etcdState]
  iintro ⟨⟨%t, #Ht, %Hlocked⟩, Hs⟩
  ihave ⟨%A, #HA, %Ha⟩ := kmEtcdState_elim γ a pfx t $$ Ht
  ihave ⟨%B, #HB, %Hb⟩ := kmEtcdState_elim γ b pfx s $$ Hs
  ihave %Hcmp := kmLog_two γ A B $$ [$HA $HB]
  iexists B
  iframe HB
  ipureintro
  obtain ⟨T, pA, pB, -⟩ := Hcmp
  obtain ⟨ha0, ha, rfl⟩ := Ha
  obtain ⟨hb0, hb, rfl⟩ := Hb
  refine ⟨by omega, ?_⟩
  intro hd
  obtain ⟨v, hv, hk, hc⟩ := Hlocked.1
  rw [← stateAt_of_prefix pA (r := _) (by omega),
    stateAt_of_prefix pB (r := (sint.Z a).toNat) (by omega)] at hv
  obtain ⟨w, hw, hwk, hwc⟩ := same_create_until k c B (sint.Z a).toNat (sint.Z b).toNat
    (by omega) (by omega) ⟨v, (mem_underPfx.mp hv).1, hk, hc⟩ hd
  exact ⟨w, mem_underPfx.mpr ⟨hw, by rw [hwk]; exact hp⟩, hwk, hwc⟩

/-- The point read exposes its actual response slice. A deletion in the
interval (including lease expiry) is the only way this check can fail. -/
def liveReply (γ : KMNames) (k : GoString) (c a : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (sl : GoSlice) (L : Log),
    getRespRev resp R ∗ etcdReached (EM := etcdModelOfKV γ) R ∗ kmLog γ L ∗
    ⌜sint.Z a ≤ sint.Z R ∧ (sint.Z R).toNat < L.length⌝ ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    □ (⌜noKeyDelete k (sint.Z a).toNat (sint.Z R).toNat L⌝ -∗
        ∃ (p : Loc) (v : EtcdKv), ⌜sl.len = W64 1 ∧ v.key = k ∧ v.createRev = c⌝ ∗
          sl ↦*□ [p] ∗ kvValAt p v))

theorem liveReply_of_point (γ : KMNames) (pfx key : GoString) (c a : w64) (resp : Loc)
    (hp : pfx <+: key) :
    lockedAt (GF := GF) (EM := etcdModelOfKV γ) pfx key c a ∗
      pointReply (EM := etcdModelOfKV γ) pfx key a resp ⊢ liveReply γ key c a resp := by
  unfold pointReply
  iintro ⟨Hlock, %R, %s, %sl, #Hrev, #HR, #Hs, %hle, #Hsl, Hdata⟩
  rw [etcdModelOfKV_etcdState]
  ihave ⟨%L, #HL, %H⟩ := held_until_read γ pfx key c a R s hle hp $$ [$Hlock $Hs]
  unfold liveReply
  iexists R, sl, L
  iframe Hrev HR HL Hsl
  isplitr
  · ipureintro; exact ⟨hle, H.1⟩
  icases Hdata with (%Hnil | ⟨%p, %v, %Hv, #Hps, #Hval⟩)
  · iintro !> %Hd
    obtain ⟨w, hw, hwk, _⟩ := H.2 Hd
    exact False.elim (Hnil.2 w hw hwk)
  iintro !> %Hd
  obtain ⟨w, hw, hwk, hwc⟩ := H.2 Hd
  iexists p, v
  iframe Hps Hval
  ipureintro
  exact ⟨Hv.1, Hv.2.2.1, by rw [Hv.2.2.2 w hw hwk]; exact hwc⟩

theorem leader_live (γ : KMNames) (pfx : GoString) (v : EtcdKv) (R : w64) :
    leaderKvAt (GF := GF) (EM := etcdModelOfKV γ) pfx v R ⊢
      lockedAt (EM := etcdModelOfKV γ) pfx v.key v.createRev R := by
  unfold leaderKvAt lockedAt
  iintro ⟨%s, #Hs, %H⟩
  iexists s
  iframe Hs
  ipureintro; exact H.locked

/-- A later linearizable point check after a successful acquisition or Leader. -/
theorem wp_Get_after_acquire (γ : KMNames) (kv ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (pfx key : GoString) (c r : w64) (hp : pfx <+: key)
    (hk : key.length ≤ 2 ^ 28) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV (EM := etcdModelOfKV γ) kv pfx ∗ etcdReached (EM := etcdModelOfKV γ) r ∗
     lockedAt (EM := etcdModelOfKV γ) pfx key c r }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ liveReply γ key c r resp) }} := by
  iintro %Φ ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hr, Hlock⟩ HΦ
  iapply wp_Get_point (EM := etcdModelOfKV γ) kv ctx cs pfx key r hp hk $$ [Hlt] [Hlock HΦ]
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
  iapply liveReply_of_point γ pfx key c r resp hp $$ [$Hlock $Hrsp]
