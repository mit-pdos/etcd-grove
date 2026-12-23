/- A point read after Unlock or Resign can see a new creation of the same key.
The prior creation cannot come back, even if another client acquires in between. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderGetLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.UnlockNetworkLinked
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvElection
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutexLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency client mvcc txn

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Unlock deletes in the full key space. Narrow its result to the prefix of
the later point read, using the same observed log at the same revision. -/
theorem unlock_retired (γ : KMNames) (pfx key : GoString) (c : w64) (m : HdrM) :
    v3lock.unlockAfter (GF := GF) γ key c m ⊢
      ⌜sint.Z c ≤ sint.Z m.revision⌝ ∗
      etcdReached (EM := etcdModelOfKV γ) m.revision ∗
      notLeaderAt (EM := etcdModelOfKV γ) pfx key c m.revision := by
  unfold v3lock.unlockAfter v3lock.unlockResult etcdAbsent notLeaderAt
  rw [etcdModelOfKV_etcdState]
  iintro ⟨Hle, -, #Hr, %s, #Hs, %Ha⟩
  ihave ⟨%L, #HL, %H⟩ := kmEtcdState_elim γ m.revision [] s $$ Hs
  iframe Hle Hr
  iexists underPfx pfx (stateAt L (sint.Z m.revision).toNat)
  isplitr
  · iintro !>
    unfold kmEtcdState
    iexists L
    iframe HL
    ipureintro; exact ⟨H.1, H.2.1, rfl⟩
  ipureintro
  rintro ⟨v, hv, hk, _⟩
  apply Ha v _ hk
  rw [H.2.2]
  exact mem_underPfx.mpr ⟨(mem_underPfx.mp hv).1, List.nil_prefix⟩

variable [EM : EtcdModel GF]

/-- Recover the header and the exact point-read alternatives once, for both
the live and retired checks. The singleton retains the actual record. -/
def pointReply (pfx key : GoString) (a : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (s : List EtcdKv) (sl : GoSlice),
    getRespRev resp R ∗ etcdReached R ∗ □ etcdState R pfx s ∗
    ⌜sint.Z a ≤ sint.Z R⌝ ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    (⌜sl.len = W64 0 ∧ ∀ v ∈ s, v.key ≠ key⌝ ∨
      ∃ (p : Loc) (v : EtcdKv), ⌜sl.len = W64 1 ∧ v ∈ s ∧ v.key = key ∧
        ∀ w ∈ s, w.key = key → v = w⌝ ∗ sl ↦*□ [p] ∗ kvValAt p v))

theorem pointReply_of_get (pfx key : GoString) (a : w64) (resp : Loc)
    (hp : pfx <+: key) :
    kvGetResultR (GF := GF) pfx a (keyOp key) resp GoInterface.nil ⊢
      pointReply pfx key a resp := by
  unfold kvGetResultR
  iintro (%Hne | ⟨-, %R, #Hrev, #HR, %Hle, Hkvs⟩)
  · exact False.elim (Hne rfl)
  obtain ⟨-, hk, he, hr, hl⟩ := keyOp_t key
  rw [ite_eq_right (c := (keyOp key).isPrefixGet pfx = true)
    (by rw [keyOp_isPrefixGet]; simp)]
  unfold getRespRange
  rw [ite_eq_left (show (keyOp key).base.rev = W64 0 ∧
    KeyRangeUnder pfx (keyOp key).key (keyOp key).base.rangeEnd from
    ⟨hr, by rw [hk, he]; exact keyRangeUnder_key pfx key hp⟩)]
  icases Hkvs with ⟨%s, %sl, %ps, %kvs, #Hs, %Hwf, #Hsl, #Hps, #Hvals, %Hok⟩
  iunfold kvPtrsAt at Hvals
  icases Hvals with ⟨%Hlen, #Hget⟩
  ihave %Hn := ownSlice_len $$ Hps
  obtain ⟨Ha, Hb⟩ := keyOp_kvs pfx key s kvs Hwf Hok
  unfold pointReply
  iexists R, s, sl
  iframe Hrev HR Hs Hsl
  isplitr
  · ipureintro; exact Hle.1 hl
  by_cases hex : ∃ v ∈ s, v.key = key
  · obtain ⟨v, hv, hvk⟩ := hex
    have hall : ∀ w ∈ s, w.key = key → v = w := by
      intro w hw hwk
      simpa using (Hb v hv hvk).symm.trans (Hb w hw hwk)
    have hs := Hb v hv hvk
    subst kvs
    have hps : ∃ p, ps = [p] := by
      cases ps with
      | nil => cases Hlen
      | cons p ps =>
        cases ps with
        | nil => exact ⟨p, rfl⟩
        | cons _ _ => simp at Hlen
    obtain ⟨p, rfl⟩ := hps
    iright
    iexists p, v
    iframe Hps
    isplitr
    · ipureintro; refine ⟨?_, hv, hvk, hall⟩; simp at Hn; word
    iapply Hget $$ %(0 : Nat) %p %v
    all_goals ipureintro; rfl
  · ileft
    ipureintro
    have h := fun v hv h => hex ⟨v, hv, h⟩
    rw [Ha h] at Hlen
    rw [Hlen] at Hn
    simp at Hn
    exact ⟨by word, h⟩

theorem wp_Get_point (kv ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (pfx key : GoString) (r : w64) (hp : pfx <+: key)
    (hk : key.length ≤ 2 ^ 28) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV kv pfx ∗ etcdReached r }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ pointReply pfx key r resp) }} := by
  iintro %Φ ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hr⟩ HΦ
  iunfold isQueueKV at Hkv
  ihave #Hopts : optsAt (GF := GF) slice.nil ([] : List (OpFull → OpFull)) $$ []
  · iapply optsAt_nil
  ihave #HG := Hkv $$ %ctx %cs %key %slice.nil %([] : List (OpFull → OpFull)) %r
  iapply HG $$ [Hlt] [HΦ]
  · iframe Hlt Hctx Hmd Hopts Hr
    ipureintro
    exact ⟨keyOp_not_panics, (keyOp_t key).1, keyOp_exact key,
      (keyOp_t key).2.2.2.2, keyOp_size hk⟩
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  by_cases he : err = GoInterface.nil
  · subst err
    iright
    isplitr
    · ipureintro; rfl
    have hg := pointReply_of_get (GF := GF) pfx key r resp hp
    unfold keyOp at hg
    iapply hg $$ Hres
  ileft; ipureintro; exact he

/-- Either the slice is empty or its only element has a different CreateRevision. -/
def retiredReply (resp : Loc) (c : w64) : IProp GF :=
  iprop(∃ sl : GoSlice,
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
      (⌜sl.len = W64 0⌝ ∨ ∃ (p : Loc) (v : EtcdKv),
        ⌜sl.len = W64 1 ∧ v.createRev ≠ c⌝ ∗ sl ↦*□ [p] ∗ kvValAt p v))

theorem retiredReply_of_point (pfx key : GoString) (c r : w64) (resp : Loc)
    (hc : sint.Z c ≤ sint.Z r) :
    notLeaderAt (GF := GF) pfx key c r ∗ pointReply pfx key r resp ⊢ retiredReply resp c := by
  unfold notLeaderAt pointReply retiredReply
  iintro ⟨⟨%t, #Ht, %Hno⟩, %R, %s, %sl, -, -, #Hs, %Hle, #Hsl, Hdata⟩
  iexists sl
  iframe Hsl
  icases Hdata with (%Hnil | ⟨%p, %v, %Hv, #Hps, #Hval⟩)
  · ileft; ipureintro; exact Hnil.1
  ihave %Hback := etcdState_create_persist R r pfx s t $$ [$Hs $Ht]
  iright
  iexists p, v
  iframe Hps Hval
  ipureintro
  refine ⟨Hv.1, ?_⟩
  intro heq
  obtain ⟨w, hw, hwk, hwc⟩ := Hback v Hv.2.1 (by rw [heq]; exact hc) Hle
  exact Hno ⟨w, hw, hwk.trans Hv.2.2.1, hwc.trans heq⟩

/-- A linearizable point read with a release as its lower bound. The creation
revision was observed by the time of the release. No quiescence is required. -/
theorem wp_Get_after_release (kv ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (pfx key : GoString) (c r : w64) (hp : pfx <+: key)
    (hk : key.length ≤ 2 ^ 28) (hc : sint.Z c ≤ sint.Z r) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV kv pfx ∗ etcdReached r ∗ notLeaderAt pfx key c r }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ retiredReply resp c) }} := by
  iintro %Φ ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hr, Hno⟩ HΦ
  iapply wp_Get_point kv ctx cs pfx key r hp hk $$ [Hlt] [Hno HΦ]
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
  iapply retiredReply_of_point pfx key c r resp hc $$ [$Hno $Hrsp]
